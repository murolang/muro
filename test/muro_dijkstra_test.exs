defmodule Muro.DijkstraTest do
  use ExUnit.Case, async: true

  test "examples/dijkstra.muro checks with no axioms and proves reachability and optimality" do
    assert Muro.check_file("examples/dijkstra.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!("examples/dijkstra.muro"))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))

    assert Enum.any?(parsed, fn
             %{kind: :import, path: "std:pq.muro"} -> true
             _ -> false
           end)

    for {name, head} <- [
          {"dijkstra-reach", "HasPath"},
          {"dijkstra-reach-spec", "ReachSpec"},
          {"dijkstra-optimal", "DistLe"},
          {"dijkstra-optimal-le", "Le"},
          {"dijkstra-unreachable", :empty},
          {"dijkstra-src-zero", :idt},
          {"dijkstraRoutes-strip", :idt},
          {"dijkstraRoutes-dist-eq", :idt},
          {"dijkstraRoutes-pred-inv", "PredInv"},
          {"shortestRoute-spec", "ShortestRouteSpec"},
          {"shortestRoute-valid-path", "IsPath"},
          {"shortestRoute-weight-eq", :idt},
          {"shortestRoute-dist-eq", :idt},
          {"shortestRoute-weight-eq-computed", :idt},
          {"shortestRoute-optimal", "RouteOptimal"},
          {"shortestRoute-unreachable", "NoPathBetween"},
          {"shortestRoute-reachable-found", :empty},
          {"shortestRoute-src", :idt},
          {"shortestRoute-resultDist-eq", :idt},
          {"route-weight-dist-implies-computed", :idt},
          {"route-valid-weight-implies-hasPath", "HasPath"},
          {"route-dist-opt-implies-route-optimal", "RouteOptimal"},
          {"route-computed-dist-implies-optimal", "RouteOptimal"},
          {"route-optimal-and-valid-imply-computed-dist", :idt},
          {"route-unreach-dist-implies-no-path", "NoPathBetween"},
          {"route-no-path-implies-unreach-dist", :idt}
        ] do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body, type: type} = defn, "missing #{name}"
      assert body != nil
      assert type_head(type) == head
    end

    assert {:ok, book} = Muro.Load.file("examples/dijkstra.muro")
    names = Enum.map(book, & &1.name)
    assert "PQ" in names
    assert "popMin-spec" in names
    assert "dijkstra" in names
    assert "shortestDist" in names
    assert "dijkstraRoutes" in names
    assert "routeDistOf" in names
    assert "routePredOf" in names
    assert "routeOf" in names
    assert "shortestRoute" in names
    assert "routeResultDist" in names
    assert "routeResultPath" in names
  end

  test "emitted Elixir computes exact shortest distances on ties, unreachable nodes, zero weights, self-loops, cycles, and large weights" do
    mod = Module.concat(Muro.DijkstraEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("examples/dijkstra.muro", mod)

    # Spec and evidence stay out of emitted code.
    refute src =~ "def ispath"
    refute src =~ "def haspath"
    refute src =~ "def distle"
    refute src =~ "def dijkstrainv"
    refute src =~ "def predinv"
    refute src =~ "def shortestroutespec"
    refute src =~ "dijkstra_reach"
    refute src =~ "dijkstra_optimal"
    refute src =~ "shortestRoute_spec"
    refute src =~ "shortestRoute_optimal"
    refute src =~ "stripRouteEntries"

    [{^mod, _bin}] = Code.compile_string(src)

    # 1. Empty graph: source has distance 0 and empty route, every other node is unreachable.
    assert shortest(mod, [], 0, 0) == {:just, 0}
    assert shortest(mod, [], 7, 7) == {:just, 0}
    assert shortest(mod, [], 7, 0) == :nothing
    assert shortest_route(mod, [], 0, 0) == {:routeFound, 0, nil}
    assert shortest_route(mod, [], 7, 7) == {:routeFound, 0, nil}
    assert shortest_route(mod, [], 7, 0) == :noRoute
    assert apply(mod, :routeResultDist, [:noRoute]) == :nothing
    assert apply(mod, :routeResultPath, [:noRoute]) == :nothing

    # 2. Single-node graph with zero-weight and positive-weight self-loops.
    self_only = [{3, 3, 0}, {3, 3, 5}]
    assert shortest(mod, self_only, 3, 3) == {:just, 0}
    assert shortest(mod, self_only, 3, 0) == :nothing
    assert shortest_route(mod, self_only, 3, 3) == {:routeFound, 0, nil}
    assert shortest_route(mod, self_only, 3, 0) == :noRoute

    # 3. Sample graph from the book (diamond ties, parallel edges, self-loops,
    #    zero-weight edge and cycle, unreachable node 5).
    sample = apply(mod, :sampleGraph, [])
    sample_dists = apply(mod, :dijkstra, [sample, 0])
    assert apply(mod, :distOf, [0, sample_dists]) == {:just, 0}
    assert apply(mod, :distOf, [1, sample_dists]) == {:just, 1}
    assert apply(mod, :distOf, [2, sample_dists]) == {:just, 2}
    assert apply(mod, :distOf, [3, sample_dists]) == {:just, 4}
    assert apply(mod, :distOf, [4, sample_dists]) == {:just, 4}
    assert apply(mod, :distOf, [5, sample_dists]) == :nothing
    assert apply(mod, :distOf, [99, sample_dists]) == :nothing

    sample_routes = apply(mod, :dijkstraRoutes, [sample, 0])
    assert apply(mod, :routeOf, [0, sample_routes]) == {:routeFound, 0, nil}
    assert apply(mod, :routeOf, [5, sample_routes]) == :noRoute
    assert apply(mod, :routeOf, [99, sample_routes]) == :noRoute
    assert apply(mod, :routePredOf, [0, sample_routes]) == {:just, :predNone}
    assert apply(mod, :routePredOf, [5, sample_routes]) == :nothing

    sample_edges = decode_edges(sample)

    for {v, want_dist} <- [{0, 0}, {1, 1}, {2, 2}, {3, 4}, {4, 4}] do
      res = apply(mod, :routeOf, [v, sample_routes])
      assert res == apply(mod, :shortestRoute, [sample, 0, v])
      assert {:routeFound, ^want_dist, path_list} = res
      assert apply(mod, :routeResultDist, [res]) == {:just, want_dist}
      assert apply(mod, :routeResultPath, [res]) == {:just, path_list}
      assert apply(mod, :pathWeight, [path_list]) == want_dist
      assert_valid_path(decode_edges(path_list), sample_edges, 0, v, want_dist)
    end

    # 4. Multi-way ties and indirect shorter path beating direct edge.
    ties = [
      {0, 1, 2},
      {1, 4, 3},
      {0, 2, 1},
      {2, 4, 4},
      {0, 3, 5},
      {3, 4, 0},
      {0, 4, 9},
      {4, 5, 2}
    ]

    assert_matches_oracle(mod, ties, 0, 0..6)

    assert Enum.map(0..6, &shortest(mod, ties, 0, &1)) == [
             {:just, 0},
             {:just, 2},
             {:just, 1},
             {:just, 5},
             {:just, 5},
             {:just, 7},
             :nothing
           ]

    # 5. Zero-weight cycles and zero-weight chains interleaved with positive edges.
    zero_cycles = [
      {0, 1, 0},
      {1, 2, 0},
      {2, 0, 0},
      {2, 3, 4},
      {3, 4, 0},
      {4, 3, 0},
      {4, 5, 0},
      {1, 5, 10},
      {6, 7, 0},
      {7, 6, 0}
    ]

    assert_matches_oracle(mod, zero_cycles, 0, 0..7)
    assert shortest_route(mod, zero_cycles, 0, 0) == {:routeFound, 0, nil}
    assert shortest_route(mod, zero_cycles, 0, 6) == :noRoute
    assert shortest_route(mod, zero_cycles, 0, 7) == :noRoute

    assert Enum.map(0..7, &shortest(mod, zero_cycles, 0, &1)) == [
             {:just, 0},
             {:just, 0},
             {:just, 0},
             {:just, 4},
             {:just, 4},
             {:just, 4},
             :nothing,
             :nothing
           ]

    # 6. Parallel edges in both orders (heavier first and lighter first) + self-loops.
    parallel = [
      {0, 0, 0},
      {0, 0, 10},
      {0, 1, 10},
      {0, 1, 3},
      {0, 1, 7},
      {1, 2, 2},
      {1, 2, 8},
      {0, 2, 6},
      {2, 2, 0},
      {2, 3, 1},
      {1, 3, 12}
    ]

    assert_matches_oracle(mod, parallel, 0, 0..4)
    assert shortest_route(mod, parallel, 0, 0) == {:routeFound, 0, nil}
    assert shortest_route(mod, parallel, 0, 4) == :noRoute

    assert Enum.map(0..4, &shortest(mod, parallel, 0, &1)) == [
             {:just, 0},
             {:just, 3},
             {:just, 5},
             {:just, 6},
             :nothing
           ]

    # 7. Directed asymmetry: path exists 0 -> 1 -> 2 but not 2 -> 0.
    directed = [{0, 1, 2}, {1, 2, 3}]
    assert shortest(mod, directed, 0, 2) == {:just, 5}
    assert shortest(mod, directed, 2, 0) == :nothing
    assert shortest(mod, directed, 2, 1) == :nothing
    assert shortest(mod, directed, 2, 2) == {:just, 0}
    assert_matches_oracle(mod, directed, 0, 0..2)
    assert_matches_oracle(mod, directed, 2, 0..2)

    # 8. Non-contiguous vertex IDs and large Nat weights.
    big = 10_000_000_000_000

    large_weights = [
      {42, 100, big},
      {100, 7, big},
      {42, 7, 3 * big},
      {7, 999, 0}
    ]

    assert shortest(mod, large_weights, 42, 42) == {:just, 0}
    assert shortest(mod, large_weights, 42, 100) == {:just, big}
    assert shortest(mod, large_weights, 42, 7) == {:just, 2 * big}
    assert shortest(mod, large_weights, 42, 999) == {:just, 2 * big}
    assert shortest(mod, large_weights, 42, 1) == :nothing
    assert_matches_oracle(mod, large_weights, 42, [42, 100, 7, 999, 1])

    # 9. Deterministic random small graphs checked against Bellman-Ford reference.
    :rand.seed(:exsss, {514, 1, 2})

    for _ <- 1..30 do
      n = 6
      m = :rand.uniform(14)

      edges =
        for _ <- 1..m do
          {:rand.uniform(n) - 1, :rand.uniform(n) - 1, :rand.uniform(6) - 1}
        end

      src_node = :rand.uniform(n) - 1
      assert_matches_oracle(mod, edges, src_node, 0..(n - 1))
    end
  end

  test "downstream consumer book cites reachability, optimality, unreachability, and source-zero theorems" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    path = Path.join(dir, "dijkstra_client.muro")

    File.write!(path, """
    import "dijkstra.muro"

    def use-reach-3 : evidence HasPath sampleGraph 0 3 4 :=
      dijkstra-reach sampleGraph 0 3 4 sample-dist-3

    def witness-path-3 : evidence List Edge :=
      use-reach-3 (List Edge)
        (λ (p : List Edge) → λ (_ : IsPath sampleGraph 0 3 p) → λ (_ : {pathWeight p ≡ 4 : Nat}) → p)

    def directPath03 : evidence List Edge :=
      cons (edge 0 3 9) nil

    def directPath03-valid : evidence IsPath sampleGraph 0 3 directPath03 :=
      (refl, (no (no (no (yes refl))), refl))

    def use-opt-direct : evidence Le 4 9 :=
      dijkstra-optimal-le sampleGraph 0 3 4 sample-dist-3 directPath03 directPath03-valid

    def use-unreach-5 : evidence Π (p : List Edge) → Π (_ : IsPath sampleGraph 0 5 p) → Empty :=
      dijkstra-unreachable sampleGraph 0 5 sample-dist-5-unreach

    def use-src-zero : evidence Π (+g : List Edge) → Π (+s : Nat) → {distOf s (dijkstra g s) ≡ just 0 : Maybe Nat} :=
      dijkstra-src-zero

    def use-route-valid-3 : evidence IsPath sampleGraph 0 3 (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) :=
      shortestRoute-valid-path sampleGraph 0 3 4 (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) sample-route-3

    def use-route-weight-3 : evidence {pathWeight (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) ≡ 4 : Nat} :=
      shortestRoute-weight-eq sampleGraph 0 3 4 (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) sample-route-3

    def use-route-opt-3 : evidence Le 4 9 :=
      shortestRoute-optimal sampleGraph 0 3 4 (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) sample-route-3
        directPath03 directPath03-valid

    def use-route-unreach-5 : evidence NoPathBetween sampleGraph 0 5 :=
      shortestRoute-unreachable sampleGraph 0 5 sample-route-5-unreach

    def use-route-src : evidence Π (+g : List Edge) → Π (+s : Nat) →
                                 {shortestRoute g s s ≡ routeFound 0 nil : RouteResult} :=
      shortestRoute-src

    def use-route-converse : evidence
        {just (pathWeight (cons (edge 0 2 2) (cons (edge 2 3 2) nil))) ≡ shortestDist sampleGraph 0 3 : Maybe Nat} :=
      route-optimal-and-valid-imply-computed-dist sampleGraph 0 3
        (cons (edge 0 2 2) (cons (edge 2 3 2) nil))
        use-route-valid-3
        (shortestRoute-optimal sampleGraph 0 3 4 (cons (edge 0 2 2) (cons (edge 2 3 2) nil)) sample-route-3)
    """)

    assert Muro.check_file(path) == :ok
  end

  test "refusal cases: false distance, false reachability, false route, and mode wall violation" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))

    bad_dist = Path.join(dir, "bad_dist.muro")

    File.write!(bad_dist, """
    import "dijkstra.muro"

    def wrong-dist : evidence {shortestDist sampleGraph 0 3 ≡ just 3 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_dist)
    assert msg =~ "wrong-dist"

    bad_reach = Path.join(dir, "bad_reach.muro")

    File.write!(bad_reach, """
    import "dijkstra.muro"

    def wrong-unreach : evidence {shortestDist sampleGraph 0 5 ≡ just 1 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_reach)
    assert msg =~ "wrong-unreach"

    bad_route = Path.join(dir, "bad_route.muro")

    File.write!(bad_route, """
    import "dijkstra.muro"

    def wrong-route : evidence {shortestRoute sampleGraph 0 3 ≡ routeFound 9 (cons (edge 0 3 9) nil) : RouteResult} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_route)
    assert msg =~ "wrong-route"

    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "dijkstra.muro"

    def leak : run Π (+g : List Edge) → Π (+s : Nat) → {distOf s (dijkstra g s) ≡ just 0 : Maybe Nat} :=
      dijkstra-src-zero
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"

    bad_route_wall = Path.join(dir, "bad_route_wall.muro")

    File.write!(bad_route_wall, """
    import "dijkstra.muro"

    def leakRoute : run Π (+g : List Edge) → Π (+s : Nat) → {shortestRoute g s s ≡ routeFound 0 nil : RouteResult} :=
      shortestRoute-src
    """)

    assert {:error, msg} = Muro.check_file(bad_route_wall)
    assert msg =~ "leakRoute"
    assert msg =~ "no promotion"
  end

  test "examples/dijkstra.muro emits, compiles, and runs routes in Rust, C, and ExUnit" do
    dir = tmp()
    copy = Path.join(dir, "dijkstra.muro")
    File.cp!("examples/dijkstra.muro", copy)

    assert {:ok, [h, c]} = Muro.emit_c(copy, nif: false)
    assert File.regular?(h) and File.regular?(c)

    assert {:ok, [rs]} = Muro.emit_rust(copy)
    assert File.regular?(rs)

    assert {:ok, %{source: exunit_src, tests: n}} =
             Muro.emit_exunit("examples/dijkstra.muro", Muro.DijkstraEqTest)

    assert n >= 16
    assert exunit_src =~ "sample-dist-3"
    assert exunit_src =~ "sample-route-3"
    assert exunit_src =~ "sample-route-5-unreach"

    # Compile and execute emitted Rust on sampleGraph, ties, zero-weight cycles,
    # self-loops, parallel edges, unreachable targets, and src == target.
    if System.find_executable("rustc") do
      rlib = Path.join(dir, "libdijkstra.rlib")

      {out, status} =
        System.cmd(
          "rustc",
          [
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            "-O",
            "-F",
            "unsafe_code",
            "-D",
            "warnings",
            rs,
            "-o",
            rlib
          ],
          stderr_to_stdout: true
        )

      assert status == 0, "rustc lib failed:\n#{out}"

      driver_rs = Path.join(dir, "driver.rs")
      bin_rs = Path.join(dir, "driver_rs")

      driver_body = ~S"""
      fn edge_list(items: &[(u64, u64, u64)]) -> List {
          let mut acc = nil();
          for &(u, v, w) in items.iter().rev() {
              acc = cons(muro__erase(edge(u, v, w)), acc);
          }
          acc
      }

      fn decode_edges(xs: &List) -> Vec<(u64, u64, u64)> {
          let mut out = Vec::new();
          let mut cur = xs.clone();
          loop {
              match &*cur.0 {
                  muro__node_List::nil => break,
                  muro__node_List::cons(head, tail) => {
                      let e: Edge = muro__reveal(head.clone());
                      let u = edgeFrom(e.clone());
                      let v = edgeTo(e.clone());
                      let w = edgeWeight(e);
                      out.push((u, v, w));
                      cur = tail.clone();
                  }
              }
          }
          out
      }

      fn check_route(g: &[(u64, u64, u64)], src: u64, dst: u64, want: Option<u64>) {
          let gl = edge_list(g);
          let res = shortestRoute(gl, src, dst);
          match (&*res.0, want) {
              (muro__node_RouteResult::noRoute, None) => {}
              (muro__node_RouteResult::routeFound(d, p), Some(wd)) => {
                  assert_eq!(*d, wd, "dist mismatch for {src}->{dst}");
                  let w = pathWeight(p.clone());
                  assert_eq!(w, wd, "pathWeight mismatch for {src}->{dst}");
                  let hops = decode_edges(p);
                  let mut cur = src;
                  let mut sum = 0u64;
                  for &(a, b, ew) in &hops {
                      assert_eq!(a, cur, "broken hop in {src}->{dst}");
                      assert!(g.contains(&(a, b, ew)), "edge not in graph");
                      cur = b;
                      sum += ew;
                  }
                  assert_eq!(cur, dst, "wrong end node");
                  assert_eq!(sum, wd, "summed weight mismatch");
              }
              _ => panic!("unexpected route result for {src}->{dst}"),
          }
      }

      fn main() {
          let sample = sampleGraph();
          let table = dijkstraRoutes(sample, 0);
          match &*routeOf(0, table.clone()).0 {
              muro__node_RouteResult::routeFound(0, p) => assert!(decode_edges(p).is_empty()),
              _ => panic!("sample src route mismatch"),
          }
          match &*routeOf(3, table.clone()).0 {
              muro__node_RouteResult::routeFound(4, p) => {
                  assert_eq!(decode_edges(p), vec![(0, 2, 2), (2, 3, 2)]);
              }
              _ => panic!("sample 0->3 mismatch"),
          }
          match &*routeOf(4, table.clone()).0 {
              muro__node_RouteResult::routeFound(4, p) => {
                  assert_eq!(decode_edges(p), vec![(0, 2, 2), (2, 3, 2), (3, 4, 0)]);
              }
              _ => panic!("sample 0->4 mismatch"),
          }
          match &*routeOf(5, table).0 {
              muro__node_RouteResult::noRoute => {}
              _ => panic!("sample 0->5 should be noRoute"),
          }

          // Ties, zero-weight cycles, self-loops, parallel edges, and src == target.
          let zero_cyc = [
              (0, 0, 0), (0, 1, 0), (1, 2, 0), (2, 0, 0),
              (2, 3, 4), (3, 4, 0), (4, 3, 0), (4, 5, 0),
              (1, 5, 10), (6, 7, 0), (7, 6, 0),
          ];
          check_route(&zero_cyc, 0, 0, Some(0));
          check_route(&zero_cyc, 0, 2, Some(0));
          check_route(&zero_cyc, 0, 5, Some(4));
          check_route(&zero_cyc, 0, 6, None);

          let parallel = [
              (0, 0, 0), (0, 1, 10), (0, 1, 3), (0, 1, 7),
              (1, 2, 2), (1, 2, 8), (0, 2, 6), (2, 3, 1),
          ];
          check_route(&parallel, 0, 0, Some(0));
          check_route(&parallel, 0, 1, Some(3));
          check_route(&parallel, 0, 2, Some(5));
          check_route(&parallel, 0, 3, Some(6));
          check_route(&parallel, 0, 4, None);

          println!("RUST_ROUTES_OK");
      }
      """

      File.write!(driver_rs, File.read!(rs) <> "\n" <> driver_body)

      {out, status} =
        System.cmd(
          "rustc",
          ["--edition", "2021", "-O", driver_rs, "-o", bin_rs],
          stderr_to_stdout: true
        )

      assert status == 0, "rustc driver failed:\n#{out}"
      {run_out, run_status} = System.cmd(bin_rs, [], stderr_to_stdout: true)
      assert run_status == 0, "rust driver run failed:\n#{run_out}"
      assert run_out =~ "RUST_ROUTES_OK"
    end

    # Compile and execute emitted C on the same route cases.
    if System.find_executable("cc") do
      driver_c = Path.join(dir, "driver.c")
      bin_c = Path.join(dir, "driver_c")

      File.write!(driver_c, ~S"""
      #include <assert.h>
      #include <stdio.h>
      #include <stdlib.h>
      #include "dijkstra.h"

      typedef struct { uint64_t u, v, w; } RawEdge;

      static List *make_nil(void) {
        static List nil_node = { .muro__field_tag = muro__tag_List_nil };
        return &nil_node;
      }

      static List *build_edges(const RawEdge *arr, size_t n) {
        List *acc = make_nil();
        for (size_t i = n; i > 0; i--) {
          Edge *e = (Edge *)malloc(sizeof(Edge));
          assert(e != NULL);
          e->muro__field_tag = muro__tag_Edge_edge;
          e->muro__as.edge.muro__f_0 = arr[i - 1].u;
          e->muro__as.edge.muro__f_1 = arr[i - 1].v;
          e->muro__as.edge.muro__f_2 = arr[i - 1].w;
          List *node = (List *)malloc(sizeof(List));
          assert(node != NULL);
          node->muro__field_tag = muro__tag_List_cons;
          node->muro__as.cons.muro__f_0 = (muro__slot)(uintptr_t)e;
          node->muro__as.cons.muro__f_1 = acc;
          acc = node;
        }
        return acc;
      }

      static int has_edge(const RawEdge *arr, size_t n, uint64_t a, uint64_t b, uint64_t w) {
        for (size_t i = 0; i < n; i++) {
          if (arr[i].u == a && arr[i].v == b && arr[i].w == w) return 1;
        }
        return 0;
      }

      static void check_route(const RawEdge *arr, size_t n, uint64_t src, uint64_t dst, int reachable, uint64_t want_dist) {
        List *g = build_edges(arr, n);
        RouteResult *r = shortestRoute(g, src, dst);
        if (!reachable) {
          assert(r->muro__field_tag == muro__tag_RouteResult_noRoute);
          return;
        }
        assert(r->muro__field_tag == muro__tag_RouteResult_routeFound);
        uint64_t d = r->muro__as.routeFound.muro__f_0;
        List *p = r->muro__as.routeFound.muro__f_1;
        assert(d == want_dist);
        assert(pathWeight(p) == want_dist);
        uint64_t cur = src;
        uint64_t sum = 0;
        while (p->muro__field_tag == muro__tag_List_cons) {
          Edge *e = (Edge *)(uintptr_t)p->muro__as.cons.muro__f_0;
          uint64_t a = edgeFrom(e);
          uint64_t b = edgeTo(e);
          uint64_t w = edgeWeight(e);
          assert(a == cur);
          assert(has_edge(arr, n, a, b, w));
          cur = b;
          sum += w;
          p = p->muro__as.cons.muro__f_1;
        }
        assert(cur == dst);
        assert(sum == want_dist);
      }

      int main(void) {
        List *sample = sampleGraph();
        List *table = dijkstraRoutes(sample, 0);
        RouteResult *r0 = routeOf(0, table);
        assert(r0->muro__field_tag == muro__tag_RouteResult_routeFound);
        assert(r0->muro__as.routeFound.muro__f_0 == 0);
        assert(r0->muro__as.routeFound.muro__f_1->muro__field_tag == muro__tag_List_nil);

        RouteResult *r3 = routeOf(3, table);
        assert(r3->muro__field_tag == muro__tag_RouteResult_routeFound);
        assert(r3->muro__as.routeFound.muro__f_0 == 4);
        assert(pathWeight(r3->muro__as.routeFound.muro__f_1) == 4);

        RouteResult *r5 = routeOf(5, table);
        assert(r5->muro__field_tag == muro__tag_RouteResult_noRoute);

        const RawEdge zero_cyc[] = {
          {0, 0, 0}, {0, 1, 0}, {1, 2, 0}, {2, 0, 0},
          {2, 3, 4}, {3, 4, 0}, {4, 3, 0}, {4, 5, 0},
          {1, 5, 10}, {6, 7, 0}, {7, 6, 0}
        };
        size_t nz = sizeof(zero_cyc) / sizeof(zero_cyc[0]);
        check_route(zero_cyc, nz, 0, 0, 1, 0);
        check_route(zero_cyc, nz, 0, 2, 1, 0);
        check_route(zero_cyc, nz, 0, 5, 1, 4);
        check_route(zero_cyc, nz, 0, 6, 0, 0);

        const RawEdge parallel[] = {
          {0, 0, 0}, {0, 1, 10}, {0, 1, 3}, {0, 1, 7},
          {1, 2, 2}, {1, 2, 8}, {0, 2, 6}, {2, 3, 1}
        };
        size_t np = sizeof(parallel) / sizeof(parallel[0]);
        check_route(parallel, np, 0, 0, 1, 0);
        check_route(parallel, np, 0, 1, 1, 3);
        check_route(parallel, np, 0, 2, 1, 5);
        check_route(parallel, np, 0, 3, 1, 6);
        check_route(parallel, np, 0, 4, 0, 0);

        printf("C_ROUTES_OK\n");
        return 0;
      }
      """)

      {out, status} =
        System.cmd(
          "cc",
          ["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-I", dir, c, driver_c, "-o", bin_c],
          stderr_to_stdout: true
        )

      assert status == 0, "cc compile failed:\n#{out}"
      {run_out, run_status} = System.cmd(bin_c, [], stderr_to_stdout: true)
      assert run_status == 0, "c driver run failed:\n#{run_out}"
      assert run_out =~ "C_ROUTES_OK"
    end
  end

  defp encode_edges(edges) do
    edges
    |> Enum.reverse()
    |> Enum.reduce(nil, fn {u, v, w}, acc -> {:cons, {:edge, u, v, w}, acc} end)
  end

  defp decode_edges(nil), do: []
  defp decode_edges({:cons, {:edge, u, v, w}, rest}), do: [{u, v, w} | decode_edges(rest)]

  defp shortest(mod, edges, src, target) do
    apply(mod, :shortestDist, [encode_edges(edges), src, target])
  end

  defp shortest_route(mod, edges, src, target) do
    apply(mod, :shortestRoute, [encode_edges(edges), src, target])
  end

  defp assert_valid_path(path_edges, graph_edges, src, target, expected_weight) do
    {end_node, total_weight} =
      Enum.reduce(path_edges, {src, 0}, fn {a, b, w} = e, {cur, acc_w} ->
        assert a == cur, "broken hop #{inspect(e)} expected from #{cur} in #{inspect(path_edges)}"
        assert e in graph_edges, "edge #{inspect(e)} not in graph #{inspect(graph_edges)}"
        {b, acc_w + w}
      end)

    assert end_node == target,
           "path #{inspect(path_edges)} ended at #{end_node}, expected #{target}"

    assert total_weight == expected_weight,
           "path #{inspect(path_edges)} weight #{total_weight} != expected #{expected_weight}"
  end

  defp assert_matches_oracle(mod, edges, src, nodes) do
    encoded = encode_edges(edges)
    table = apply(mod, :dijkstra, [encoded, src])
    route_table = apply(mod, :dijkstraRoutes, [encoded, src])
    expected = bellman_ford(edges, src, Enum.to_list(nodes))

    for v <- nodes do
      got = apply(mod, :distOf, [v, table])
      got_route_dist = apply(mod, :routeDistOf, [v, route_table])
      want = Map.get(expected, v, :nothing)

      assert got == want,
             "mismatch for node #{v} from src #{src} on #{inspect(edges)}: got #{inspect(got)}, want #{inspect(want)}"

      assert got_route_dist == want,
             "routeDistOf mismatch for node #{v} from src #{src}: got #{inspect(got_route_dist)}, want #{inspect(want)}"

      route_res = apply(mod, :routeOf, [v, route_table])
      assert route_res == apply(mod, :shortestRoute, [encoded, src, v])
      assert apply(mod, :routeResultDist, [route_res]) == want

      case want do
        :nothing ->
          assert route_res == :noRoute
          assert apply(mod, :routeResultPath, [route_res]) == :nothing

        {:just, want_d} ->
          assert {:routeFound, ^want_d, path_list} = route_res
          assert apply(mod, :routeResultPath, [route_res]) == {:just, path_list}
          assert apply(mod, :pathWeight, [path_list]) == want_d
          decoded = decode_edges(path_list)
          assert_valid_path(decoded, edges, src, v, want_d)

          if v == src do
            assert decoded == []
          end
      end
    end
  end

  # Independent nonnegative shortest-path oracle (Bellman-Ford over all nodes).
  defp bellman_ford(edges, src, extra_nodes) do
    all_nodes =
      edges
      |> Enum.flat_map(fn {u, v, _} -> [u, v] end)
      |> Kernel.++([src | extra_nodes])
      |> Enum.uniq()

    init = %{src => {:just, 0}}
    rounds = max(length(all_nodes), 1)

    Enum.reduce(1..rounds, init, fn _, dists ->
      Enum.reduce(edges, dists, fn {u, v, w}, acc ->
        case Map.get(acc, u) do
          {:just, du} ->
            cand = du + w

            case Map.get(acc, v) do
              {:just, dv} when dv <= cand -> acc
              _ -> Map.put(acc, v, {:just, cand})
            end

          _ ->
            acc
        end
      end)
    end)
  end

  defp type_head({:pi, _, _, _, body}), do: type_head(body)
  defp type_head({:app, fun, _}), do: type_head(fun)
  defp type_head({:var, name}), do: name
  defp type_head(:empty), do: :empty
  defp type_head({:idt, _, _, _}), do: :idt

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_dijkstra_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
