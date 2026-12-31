defmodule Muro.DijkstraFlatTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @loop_fns [
    "resetState",
    "siftUp",
    "siftDown",
    "relaxRange",
    "dijkstraFlatLoop",
    "flatTraceRoute",
    "edgeLenAcc",
    "maxVertexAcc",
    "csrCountDegrees",
    "csrPrefixSum",
    "csrCopyBuf",
    "csrScatter"
  ]

  test "examples/dijkstra_flat.muro checks at default fuel with zero axioms and exports core theorems" do
    assert Muro.check_file("examples/dijkstra_flat.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!("examples/dijkstra_flat.muro"))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))

    imports =
      for %{kind: :import, path: p} <- parsed, do: p

    assert "dijkstra.muro" in imports
    assert "std:word.muro" in imports

    for {name, head} <- [
          {"siftUp-spec", "HeapBufsOk"},
          {"heapPush-spec", "HeapBufsOk"},
          {"siftDown-spec", "HeapBufsOk"},
          {"heapPop-spec", "PopResOk"},
          {"resetState-all-unseen", "BufModelU8"},
          {"flat-cut-le", "CutOrSettled"},
          {"settle-is-optimal", "Le"},
          {"relaxRange-spec", "RelaxResOk"},
          {"dijkstraFlatLoop-spec", "FlatResultOk"},
          {"dijkstraFlatCSR-spec", "FlatResultOk"},
          {"flatTraceRoute-sound", "R"},
          {"flatDistOf-spec", :idt},
          {"flatRouteOf-spec", "R"},
          {"flatShortestRouteSpec-implies-ShortestRouteSpec", "ShortestRouteSpec"},
          {"flatShortestRouteSpec-implies-dist-eq", :idt},
          {"flatShortestRouteSpec-route-implies-dist", :prod},
          {"flatShortestRouteSpec-noRoute-implies-unreach", :prod},
          {"dijkstraFlatCSR-dist-eq", :idt},
          {"dijkstraFlatCSR-route-spec", "FlatShortestRouteSpec"},
          {"dijkstraFlatCSR-satisfies-ShortestRouteSpec", "ShortestRouteSpec"},
          {"csrBuild-spec", :var_r},
          {"shortestDistFlatSized-eq", :idt},
          {"shortestRouteFlatSized-spec", "FlatShortestRouteSpec"},
          {"shortestDistFlat-eq", :idt},
          {"shortestRouteFlat-spec", "FlatShortestRouteSpec"},
          {"shortestRouteFlat-satisfies-ShortestRouteSpec", "ShortestRouteSpec"}
        ] do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body, type: type} = defn, "missing theorem #{name}"
      assert body != nil

      if head != :var_r do
        assert type_head(type) == head,
               "unexpected type head for #{name}: #{inspect(type_head(type))}"
      end
    end

    for eq_name <- [
          "flat-edge-src-eq-target",
          "flat-edge-parallel-dist",
          "flat-edge-tie-dist",
          "flat-edge-zero-cycle-dist",
          "flat-edge-unreach-dist",
          "flat-edge-unreach-route",
          "flat-sample-dist-0",
          "flat-sample-dist-1",
          "flat-sample-dist-2",
          "flat-sample-dist-3",
          "flat-sample-dist-4",
          "flat-sample-dist-5",
          "flat-empty-dist-src",
          "flat-empty-dist-other",
          "flat-sample-route-0",
          "flat-sample-route-1",
          "flat-sample-route-2",
          "flat-sample-route-3",
          "flat-sample-route-4",
          "flat-sample-route-5",
          "flat-empty-route-src",
          "flat-empty-route-other"
        ] do
      defn = Enum.find(parsed, &(&1[:name] == eq_name))
      assert %{mode: :evidence, body: :rfl} = defn, "missing refl equation #{eq_name}"
    end

    assert {:ok, book} = Muro.Load.file("examples/dijkstra_flat.muro")
    names = Enum.map(book, & &1.name)

    for run_name <- [
          "dijkstraFlatCSR",
          "flatDistOf",
          "flatRouteOf",
          "shortestDistFlat",
          "shortestRouteFlat",
          "flatEdgeCaseGraph",
          "dijkstra",
          "shortestDist",
          "dijkstraRoutes",
          "shortestRoute"
        ] do
      assert run_name in names, "missing run #{run_name}"
    end
  end

  test "emitted C and Rust have non-recursive loops, zero unsafe Rust, and pass edge-case, random, overflow, and scale tests" do
    dir = tmp()
    copy_books(dir)
    book_path = Path.join(dir, "dijkstra_flat.muro")

    assert {:ok, [h_path, c_path]} = Muro.emit_c(book_path, nif: false)
    assert {:ok, [rs_path]} = Muro.emit_rust(book_path)

    c_src = File.read!(c_path)
    rs_src = File.read!(rs_path)

    # Spec and evidence stay out of emitted code.
    for erased <- [
          "FlatLoopInv",
          "FlatDoneInv",
          "FlatShortestRouteSpec",
          "CSRValid",
          "GraphFitsU64",
          "ShortestPlusEdgeFits",
          "dijkstraFlatCSR_dist_eq",
          "shortestRouteFlat_spec"
        ] do
      refute c_src =~ erased
      refute rs_src =~ erased
    end

    refute rs_src =~ "unsafe"

    # Confirm every iterative loop lowered to a non-recursive loop with no self-call.
    for fn_name <- @loop_fns do
      c_body = extract_c_body!(c_src, fn_name)
      assert c_body =~ "for (;;)", "expected C for(;;) loop in #{fn_name}"

      refute Regex.match?(~r/\b#{Regex.escape(fn_name)}\s*\(/, c_body),
             "unexpected self-recursion in C #{fn_name}"

      rs_body = extract_rust_body!(rs_src, fn_name)
      assert rs_body =~ "muro__tco: loop", "expected Rust 'muro__tco: loop in #{fn_name}"

      refute Regex.match?(~r/\b#{Regex.escape(fn_name)}\s*\(/, rs_body),
             "unexpected self-recursion in Rust #{fn_name}"
    end

    # Confirm core Dijkstra and heap loops perform no heap/arena allocations or clones.
    for core_fn <- ["resetState", "siftUp", "siftDown", "relaxRange", "dijkstraFlatLoop"] do
      c_body = extract_c_body!(c_src, core_fn)
      refute c_body =~ "muro__ALLOC", "unexpected C allocation in #{core_fn}"
      refute c_body =~ "calloc", "unexpected calloc in #{core_fn}"
      refute c_body =~ "malloc", "unexpected malloc in #{core_fn}"

      rs_body = extract_rust_body!(rs_src, core_fn)
      refute rs_body =~ "Arc::new", "unexpected Arc::new in Rust #{core_fn}"
      refute rs_body =~ "Rc::new", "unexpected Rc::new in Rust #{core_fn}"
      refute rs_body =~ "Box::new", "unexpected Box::new in Rust #{core_fn}"
      refute rs_body =~ "vec![", "unexpected vec! in Rust #{core_fn}"
      refute rs_body =~ ".clone()", "unexpected .clone() in Rust #{core_fn}"
    end

    assert File.exists?(h_path)

    if System.find_executable("cc") do
      run_c_driver(dir, c_path)
    end

    if System.find_executable("rustc") do
      run_rust_driver(dir, rs_path)
    end
  end

  defp run_c_driver(dir, c_path) do
    driver_c = Path.join(dir, "driver.c")
    bin_c = Path.join(dir, "driver_c")

    File.write!(driver_c, ~S"""
    #include <assert.h>
    #include <limits.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>
    #include "dijkstra_flat.h"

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

    static int has_edge(const RawEdge *arr, size_t m, uint64_t a, uint64_t b, uint64_t w) {
      for (size_t i = 0; i < m; i++) {
        if (arr[i].u == a && arr[i].v == b && arr[i].w == w) return 1;
      }
      return 0;
    }

    static void verify_route_result(
        const RawEdge *arr, size_t m, uint64_t src, uint64_t dst,
        int want_reach, uint64_t want_dist, RouteResult *r) {
      if (!want_reach) {
        assert(r->muro__field_tag == muro__tag_RouteResult_noRoute);
        return;
      }
      assert(r->muro__field_tag == muro__tag_RouteResult_routeFound);
      uint64_t d = r->muro__as.routeFound.muro__f_0;
      List *p = r->muro__as.routeFound.muro__f_1;
      assert(d == want_dist);
      assert(pathWeight(p) == want_dist);
      if (src == dst) {
        assert(p->muro__field_tag == muro__tag_List_nil);
      }
      uint64_t cur = src;
      uint64_t sum = 0;
      while (p->muro__field_tag == muro__tag_List_cons) {
        Edge *e = (Edge *)(uintptr_t)p->muro__as.cons.muro__f_0;
        uint64_t a = edgeFrom(e);
        uint64_t b = edgeTo(e);
        uint64_t w = edgeWeight(e);
        assert(a == cur);
        assert(has_edge(arr, m, a, b, w));
        cur = b;
        sum += w;
        p = p->muro__as.cons.muro__f_1;
      }
      assert(cur == dst);
      assert(sum == want_dist);
    }

    static void check_flat_vs_ref(const RawEdge *arr, size_t m, uint64_t src, uint64_t dst) {
      List *g = build_edges(arr, m);
      Maybe *ref_d = shortestDist(g, src, dst);
      Maybe *flat_d = shortestDistFlat(g, src, dst);
      RouteResult *flat_r = shortestRouteFlat(g, src, dst);

      assert(ref_d->muro__field_tag == flat_d->muro__field_tag);
      if (ref_d->muro__field_tag == muro__tag_Maybe_nothing) {
        verify_route_result(arr, m, src, dst, 0, 0, flat_r);
      } else {
        uint64_t rd = (uint64_t)ref_d->muro__as.just.muro__f_0;
        uint64_t fd = (uint64_t)flat_d->muro__as.just.muro__f_0;
        assert(rd == fd);
        verify_route_result(arr, m, src, dst, 1, fd, flat_r);
      }
    }

    static FlatResult make_csr_state(const RawEdge *arr, size_t m, size_t n) {
      uint64_t *off = (uint64_t *)calloc(n + 1, sizeof(uint64_t));
      uint64_t *cur = (uint64_t *)calloc(n + 1, sizeof(uint64_t));
      uint64_t *adj_to = (uint64_t *)calloc(m > 0 ? m : 1, sizeof(uint64_t));
      uint64_t *adj_w = (uint64_t *)calloc(m > 0 ? m : 1, sizeof(uint64_t));
      uint64_t *dist = (uint64_t *)calloc(n > 0 ? n : 1, sizeof(uint64_t));
      uint8_t *st = (uint8_t *)calloc(n > 0 ? n : 1, sizeof(uint8_t));
      uint64_t *pnode = (uint64_t *)calloc(n > 0 ? n : 1, sizeof(uint64_t));
      uint64_t *pw = (uint64_t *)calloc(n > 0 ? n : 1, sizeof(uint64_t));
      uint64_t *hd = (uint64_t *)calloc(m + 1, sizeof(uint64_t));
      uint64_t *hn = (uint64_t *)calloc(m + 1, sizeof(uint64_t));
      assert(off && cur && adj_to && adj_w && dist && st && pnode && pw && hd && hn);

      for (size_t i = 0; i < m; i++) {
        off[arr[i].u + 1]++;
      }
      for (size_t i = 0; i < n; i++) {
        off[i + 1] += off[i];
      }
      memcpy(cur, off, (n + 1) * sizeof(uint64_t));
      for (size_t i = 0; i < m; i++) {
        uint64_t pos = cur[arr[i].u]++;
        adj_to[pos] = arr[i].v;
        adj_w[pos] = arr[i].w;
      }
      free(cur);

      muro__buf_u64 b_off = { .p = off, .n = (uint64_t)(n + 1) };
      muro__buf_u64 b_to = { .p = adj_to, .n = (uint64_t)m };
      muro__buf_u64 b_w = { .p = adj_w, .n = (uint64_t)m };
      muro__buf_u64 b_dist = { .p = dist, .n = (uint64_t)n };
      muro__buf_u8 b_st = { .p = st, .n = (uint64_t)n };
      muro__buf_u64 b_pn = { .p = pnode, .n = (uint64_t)n };
      muro__buf_u64 b_pw = { .p = pw, .n = (uint64_t)n };
      muro__buf_u64 b_hd = { .p = hd, .n = (uint64_t)(m + 1) };
      muro__buf_u64 b_hn = { .p = hn, .n = (uint64_t)(m + 1) };
      FlatResult r;
      r.muro__field_tag = muro__tag_FlatResult_flatResult;
      r.muro__as.flatResult.muro__f_0 = b_off;
      r.muro__as.flatResult.muro__f_1 = b_to;
      r.muro__as.flatResult.muro__f_2 = b_w;
      r.muro__as.flatResult.muro__f_3 = b_dist;
      r.muro__as.flatResult.muro__f_4 = b_st;
      r.muro__as.flatResult.muro__f_5 = b_pn;
      r.muro__as.flatResult.muro__f_6 = b_pw;
      r.muro__as.flatResult.muro__f_7 = b_hd;
      r.muro__as.flatResult.muro__f_8 = b_hn;
      return r;
    }

    static void free_csr_state(FlatResult r) {
      free(r.muro__as.flatResult.muro__f_0.p);
      free(r.muro__as.flatResult.muro__f_1.p);
      free(r.muro__as.flatResult.muro__f_2.p);
      free(r.muro__as.flatResult.muro__f_3.p);
      free(r.muro__as.flatResult.muro__f_4.p);
      free(r.muro__as.flatResult.muro__f_5.p);
      free(r.muro__as.flatResult.muro__f_6.p);
      free(r.muro__as.flatResult.muro__f_7.p);
      free(r.muro__as.flatResult.muro__f_8.p);
    }

    static FlatResult run_csr_query(FlatResult st, size_t n, size_t m, uint64_t src) {
      return dijkstraFlatCSR(
          (muro__nat)n, (muro__nat)m, (muro__nat)src,
          st.muro__as.flatResult.muro__f_0,
          st.muro__as.flatResult.muro__f_1,
          st.muro__as.flatResult.muro__f_2,
          st.muro__as.flatResult.muro__f_3,
          st.muro__as.flatResult.muro__f_4,
          st.muro__as.flatResult.muro__f_5,
          st.muro__as.flatResult.muro__f_6,
          st.muro__as.flatResult.muro__f_7,
          st.muro__as.flatResult.muro__f_8);
    }

    static uint64_t g_rng = 0x123456789abcdef0ULL;
    static uint64_t next_u64(void) {
      g_rng += 0x9e3779b97f4a7c15ULL;
      uint64_t z = g_rng;
      z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
      z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
      return z ^ (z >> 31);
    }

    int main(void) {
      /* 1. Empty graph and src == target */
      check_flat_vs_ref(NULL, 0, 0, 0);
      check_flat_vs_ref(NULL, 0, 5, 5);
      check_flat_vs_ref(NULL, 0, 5, 0);

      /* 2. Ties, parallel edges, self-loops, zero-weight edges and cycles, unreachable */
      const RawEdge edge_cases[] = {
        {0, 0, 0}, {0, 0, 9},
        {0, 1, 10}, {0, 1, 2}, {0, 1, 7},
        {0, 2, 2}, {1, 3, 2}, {2, 3, 2},
        {3, 4, 0}, {4, 3, 0}, {4, 5, 1},
        {6, 7, 0}, {7, 6, 0}
      };
      size_t nec = sizeof(edge_cases) / sizeof(edge_cases[0]);
      for (uint64_t s = 0; s <= 7; s++) {
        for (uint64_t t = 0; t <= 8; t++) {
          check_flat_vs_ref(edge_cases, nec, s, t);
        }
      }

      /* 3. Buffer reuse across multiple CSR queries + OOB target safety */
      FlatResult st = make_csr_state(edge_cases, nec, 8);
      for (uint64_t s = 0; s < 8; s++) {
        st = run_csr_query(st, 8, nec, s);
        for (uint64_t t = 0; t <= 10; t++) {
          FlatDistOut *dout = flatDistOf(t, st);
          Maybe *dm = dout->muro__as.flatDistOut.muro__f_0;
          st = dout->muro__as.flatDistOut.muro__f_1;

          FlatRouteOut *rout = flatRouteOf(8, s, t, st);
          RouteResult *rr = rout->muro__as.flatRouteOut.muro__f_0;
          st = rout->muro__as.flatRouteOut.muro__f_1;

          List *g = build_edges(edge_cases, nec);
          Maybe *ref_d = shortestDist(g, s, t);
          assert(dm->muro__field_tag == ref_d->muro__field_tag);
          if (ref_d->muro__field_tag == muro__tag_Maybe_nothing) {
            verify_route_result(edge_cases, nec, s, t, 0, 0, rr);
          } else {
            uint64_t want = (uint64_t)ref_d->muro__as.just.muro__f_0;
            assert((uint64_t)dm->muro__as.just.muro__f_0 == want);
            verify_route_result(edge_cases, nec, s, t, 1, want, rr);
          }
        }
      }
      free_csr_state(st);

      /* 4. U64 overflow safety: overflowing edge is safely skipped without wrap */
      const RawEdge ovf_edges[] = {
        {0, 1, 10},
        {1, 2, UINT64_MAX - 5},
        {0, 2, 100}
      };
      FlatResult st_ovf = make_csr_state(ovf_edges, 3, 3);
      st_ovf = run_csr_query(st_ovf, 3, 3, 0);
      FlatDistOut *ovf_d = flatDistOf(2, st_ovf);
      assert(ovf_d->muro__as.flatDistOut.muro__f_0->muro__field_tag == muro__tag_Maybe_just);
      assert((uint64_t)ovf_d->muro__as.flatDistOut.muro__f_0->muro__as.just.muro__f_0 == 100);
      free_csr_state(ovf_d->muro__as.flatDistOut.muro__f_1);

      /* 5. Deterministic random graphs vs reference dijkstra.muro */
      for (int trial = 0; trial < 30; trial++) {
        size_t n = 7;
        size_t m = (size_t)(next_u64() % 18);
        RawEdge rand_edges[20];
        for (size_t i = 0; i < m; i++) {
          rand_edges[i].u = next_u64() % n;
          rand_edges[i].v = next_u64() % n;
          rand_edges[i].w = next_u64() % 7;
        }
        uint64_t s = next_u64() % n;
        for (uint64_t t = 0; t < n; t++) {
          check_flat_vs_ref(rand_edges, m, s, t);
        }
      }

      /* 6. Non-recursive scale check: 25,000-node chain (deep route + heap + reset) */
      const size_t chain_n = 25000;
      const size_t chain_m = chain_n - 1;
      RawEdge *chain = (RawEdge *)malloc(chain_m * sizeof(RawEdge));
      assert(chain != NULL);
      for (size_t i = 0; i < chain_m; i++) {
        chain[i].u = (uint64_t)i;
        chain[i].v = (uint64_t)(i + 1);
        chain[i].w = (uint64_t)((i % 5) + 1);
      }
      uint64_t want_total = 0;
      for (size_t i = 0; i < chain_m; i++) want_total += chain[i].w;

      FlatResult st_chain = make_csr_state(chain, chain_m, chain_n);
      st_chain = run_csr_query(st_chain, chain_n, chain_m, 0);
      FlatRouteOut *chain_out = flatRouteOf(chain_n, 0, chain_n - 1, st_chain);
      RouteResult *cr = chain_out->muro__as.flatRouteOut.muro__f_0;
      assert(cr->muro__field_tag == muro__tag_RouteResult_routeFound);
      assert(cr->muro__as.routeFound.muro__f_0 == want_total);
      /* Walk returned route without recursion */
      List *p = cr->muro__as.routeFound.muro__f_1;
      size_t hops = 0;
      uint64_t cur_v = 0;
      uint64_t sum_w = 0;
      while (p->muro__field_tag == muro__tag_List_cons) {
        Edge *e = (Edge *)(uintptr_t)p->muro__as.cons.muro__f_0;
        assert(edgeFrom(e) == cur_v);
        assert(edgeTo(e) == cur_v + 1);
        sum_w += edgeWeight(e);
        cur_v++;
        hops++;
        p = p->muro__as.cons.muro__f_1;
      }
      assert(hops == chain_m);
      assert(cur_v == chain_n - 1);
      assert(sum_w == want_total);
      free_csr_state(chain_out->muro__as.flatRouteOut.muro__f_1);
      free(chain);

      printf("C_FLAT_DIJKSTRA_OK\n");
      return 0;
    }
    """)

    {out, status} =
      System.cmd(
        "cc",
        [
          "-std=c11",
          "-Wall",
          "-Wextra",
          "-Werror",
          "-O2",
          "-I",
          dir,
          c_path,
          driver_c,
          "-o",
          bin_c
        ],
        stderr_to_stdout: true
      )

    assert status == 0, "C compile failed:\n#{out}"
    {run_out, run_status} = System.cmd(bin_c, [], stderr_to_stdout: true)
    assert run_status == 0, "C driver failed:\n#{run_out}"
    assert run_out =~ "C_FLAT_DIJKSTRA_OK"
  end

  defp run_rust_driver(dir, rs_path) do
    rlib = Path.join(dir, "libdijkstra_flat.rlib")

    {lib_out, lib_status} =
      System.cmd(
        "rustc",
        [
          "--edition",
          "2021",
          "--crate-type",
          "lib",
          "-C",
          "opt-level=2",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          rs_path,
          "-o",
          rlib
        ],
        stderr_to_stdout: true
      )

    assert lib_status == 0, "rustc lib check failed:\n#{lib_out}"

    driver_rs = Path.join(dir, "driver.rs")
    bin_rs = Path.join(dir, "driver_rs")
    rs_src = File.read!(rs_path)

    harness = ~S"""

    fn build_edge_list(edges: &[(u64, u64, u64)]) -> List {
        let mut acc = nil();
        for &(u, v, w) in edges.iter().rev() {
            acc = cons(muro__erase(edge(u, v, w)), acc);
        }
        acc
    }

    fn decode_maybe(m: &Maybe) -> Option<u64> {
        match &*m.0 {
            muro__node_Maybe::nothing => None,
            muro__node_Maybe::just(v) => Some(muro__reveal::<muro__Nat>(v.clone())),
        }
    }

    fn decode_edges(xs: &List) -> Vec<(u64, u64, u64)> {
        let mut out = Vec::new();
        let mut cur = xs.clone();
        loop {
            match &*cur.0 {
                muro__node_List::nil => break,
                muro__node_List::cons(head, tail) => {
                    let e: Edge = muro__reveal(head.clone());
                    out.push((edgeFrom(e.clone()), edgeTo(e.clone()), edgeWeight(e)));
                    cur = tail.clone();
                }
            }
        }
        out
    }

    fn verify_route(edges: &[(u64, u64, u64)], src: u64, dst: u64, want: Option<u64>, r: &RouteResult) {
        match (want, &*r.0) {
            (None, muro__node_RouteResult::noRoute) => {}
            (Some(wd), muro__node_RouteResult::routeFound(d, path)) => {
                assert_eq!(*d, wd);
                assert_eq!(pathWeight(path.clone()), wd);
                let hops = decode_edges(path);
                if src == dst {
                    assert!(hops.is_empty());
                }
                let mut cur = src;
                let mut sum = 0u64;
                for &(a, b, w) in &hops {
                    assert_eq!(a, cur);
                    assert!(edges.contains(&(a, b, w)), "edge ({a},{b},{w}) not in graph");
                    cur = b;
                    sum += w;
                }
                assert_eq!(cur, dst);
                assert_eq!(sum, wd);
            }
            (w, _) => panic!("route mismatch for {src}->{dst}: expected {w:?}"),
        }
    }

    fn check_flat_vs_ref(edges: &[(u64, u64, u64)], src: u64, dst: u64) {
        let g = build_edge_list(edges);
        let ref_d = decode_maybe(&shortestDist(g.clone(), src, dst));
        let flat_d = decode_maybe(&shortestDistFlat(g.clone(), src, dst));
        assert_eq!(ref_d, flat_d, "dist mismatch for {src}->{dst}");
        let flat_r = shortestRouteFlat(g, src, dst);
        verify_route(edges, src, dst, flat_d, &flat_r);
    }

    fn make_csr(edges: &[(u64, u64, u64)], n: usize) -> FlatResult {
        let m = edges.len();
        let mut off = vec![0u64; n + 1];
        for &(u, _, _) in edges {
            off[u as usize + 1] += 1;
        }
        for i in 0..n {
            off[i + 1] += off[i];
        }
        let mut cur = off.clone();
        let mut adj_to = vec![0u64; m];
        let mut adj_w = vec![0u64; m];
        for &(u, v, w) in edges {
            let pos = cur[u as usize] as usize;
            adj_to[pos] = v;
            adj_w[pos] = w;
            cur[u as usize] += 1;
        }
        flatResult(
            off,
            adj_to,
            adj_w,
            vec![0u64; n],
            vec![0u8; n],
            vec![0u64; n],
            vec![0u64; n],
            vec![0u64; m + 1],
            vec![0u64; m + 1],
        )
    }

    fn run_csr(st: FlatResult, n: u64, m: u64, src: u64) -> FlatResult {
        match st {
            FlatResult::flatResult(off, to, w, dist, state, pn, pw, hd, hn) => {
                dijkstraFlatCSR(n, m, src, off, to, w, dist, state, pn, pw, hd, hn)
            }
        }
    }

    fn unwrap_dist_out(out: FlatDistOut) -> (Maybe, FlatResult) {
        match ::std::sync::Arc::try_unwrap(out.0) {
            Ok(muro__node_FlatDistOut::flatDistOut(m, st)) => (m, st),
            Err(_) => panic!("expected unique Arc for FlatDistOut"),
        }
    }

    fn unwrap_route_out(out: FlatRouteOut) -> (RouteResult, FlatResult) {
        match ::std::sync::Arc::try_unwrap(out.0) {
            Ok(muro__node_FlatRouteOut::flatRouteOut(r, st)) => (r, st),
            Err(_) => panic!("expected unique Arc for FlatRouteOut"),
        }
    }

    fn main() {
        // 1. Empty graph and src == target
        check_flat_vs_ref(&[], 0, 0);
        check_flat_vs_ref(&[], 5, 5);
        check_flat_vs_ref(&[], 5, 0);

        // 2. Ties, parallel edges, self-loops, zero-weight edges and cycles, unreachable
        let edge_cases: Vec<(u64, u64, u64)> = vec![
            (0, 0, 0), (0, 0, 9),
            (0, 1, 10), (0, 1, 2), (0, 1, 7),
            (0, 2, 2), (1, 3, 2), (2, 3, 2),
            (3, 4, 0), (4, 3, 0), (4, 5, 1),
            (6, 7, 0), (7, 6, 0),
        ];
        for s in 0..=7 {
            for t in 0..=8 {
                check_flat_vs_ref(&edge_cases, s, t);
            }
        }

        // 3. Buffer reuse across multiple CSR queries + OOB target safety
        let mut st = make_csr(&edge_cases, 8);
        let g_list = build_edge_list(&edge_cases);
        for s in 0..8u64 {
            st = run_csr(st, 8, edge_cases.len() as u64, s);
            for t in 0..=10u64 {
                let (dm, st1) = unwrap_dist_out(flatDistOf(t, st));
                let (rr, st2) = unwrap_route_out(flatRouteOf(8, s, t, st1));
                st = st2;
                let ref_d = decode_maybe(&shortestDist(g_list.clone(), s, t));
                assert_eq!(decode_maybe(&dm), ref_d);
                verify_route(&edge_cases, s, t, ref_d, &rr);
            }
        }

        // 4. U64 overflow safety
        let ovf_edges = vec![(0, 1, 10), (1, 2, u64::MAX - 5), (0, 2, 100)];
        let st_ovf = run_csr(make_csr(&ovf_edges, 3), 3, 3, 0);
        let (ovf_m, _st_ovf) = unwrap_dist_out(flatDistOf(2, st_ovf));
        assert_eq!(decode_maybe(&ovf_m), Some(100));

        // 5. Deterministic random graphs vs reference dijkstra.muro
        let mut rng = 0x123456789abcdef0u64;
        let mut next = || -> u64 {
            rng = rng.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = rng;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        for _ in 0..30 {
            let n = 7u64;
            let m = (next() % 18) as usize;
            let mut edges = Vec::with_capacity(m);
            for _ in 0..m {
                edges.push((next() % n, next() % n, next() % 7));
            }
            let s = next() % n;
            for t in 0..n {
                check_flat_vs_ref(&edges, s, t);
            }
        }

        // 6. Non-recursive scale check: 25,000-node chain
        let chain_n = 25_000usize;
        let chain_m = chain_n - 1;
        let mut chain = Vec::with_capacity(chain_m);
        let mut want_total = 0u64;
        for i in 0..chain_m {
            let w = (i % 5 + 1) as u64;
            chain.push((i as u64, (i + 1) as u64, w));
            want_total += w;
        }
        let st_c = run_csr(make_csr(&chain, chain_n), chain_n as u64, chain_m as u64, 0);
        let (cr, _st_c) = unwrap_route_out(flatRouteOf(chain_n as u64, 0, (chain_n - 1) as u64, st_c));
        match &*cr.0 {
            muro__node_RouteResult::routeFound(d, path) => {
                assert_eq!(*d, want_total);
                let hops = decode_edges(path);
                assert_eq!(hops.len(), chain_m);
                let mut cur_v = 0u64;
                let mut sum_w = 0u64;
                for (a, b, w) in hops {
                    assert_eq!(a, cur_v);
                    assert_eq!(b, cur_v + 1);
                    sum_w += w;
                    cur_v = b;
                }
                assert_eq!(cur_v, (chain_n - 1) as u64);
                assert_eq!(sum_w, want_total);
            }
            _ => panic!("expected routeFound on chain"),
        }

        println!("RUST_FLAT_DIJKSTRA_OK");
    }
    """

    File.write!(driver_rs, rs_src <> "\n" <> harness)

    {out, status} =
      System.cmd(
        "rustc",
        ["--edition", "2021", "-C", "opt-level=2", "-F", "unsafe_code", driver_rs, "-o", bin_rs],
        stderr_to_stdout: true
      )

    assert status == 0, "Rust compile failed:\n#{out}"
    {run_out, run_status} = System.cmd(bin_rs, [], stderr_to_stdout: true)
    assert run_status == 0, "Rust driver failed:\n#{run_out}"
    assert run_out =~ "RUST_FLAT_DIJKSTRA_OK"
  end

  defp extract_c_body!(src, fn_name) do
    re = ~r/\b#{Regex.escape(fn_name)}\s*\([^;]*\)\s*\{/

    case Regex.run(re, src, return: :index) do
      [{start, len}] ->
        brace_body(src, start + len - 1)

      nil ->
        flunk("C function #{fn_name} not found")
    end
  end

  defp extract_rust_body!(src, fn_name) do
    re = ~r/(?:pub\s+)?fn\s+(?:muro__)?#{Regex.escape(fn_name)}\s*\([^{]*\{/

    case Regex.run(re, src, return: :index) do
      [{start, len}] ->
        brace_body(src, start + len - 1)

      nil ->
        flunk("Rust function #{fn_name} not found")
    end
  end

  defp brace_body(src, open_idx) do
    rest = binary_part(src, open_idx, byte_size(src) - open_idx)
    end_off = find_matching_brace(rest, 0, 0)
    binary_part(rest, 1, end_off - 1)
  end

  defp find_matching_brace(<<"{", rest::binary>>, idx, depth),
    do: find_matching_brace(rest, idx + 1, depth + 1)

  defp find_matching_brace(<<"}", _rest::binary>>, idx, 1), do: idx

  defp find_matching_brace(<<"}", rest::binary>>, idx, depth),
    do: find_matching_brace(rest, idx + 1, depth - 1)

  defp find_matching_brace(<<_, rest::binary>>, idx, depth),
    do: find_matching_brace(rest, idx + 1, depth)

  defp copy_books(dir) do
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    File.cp!("examples/dijkstra_flat.muro", Path.join(dir, "dijkstra_flat.muro"))
  end

  defp type_head({:pi, _, _, _, body}), do: type_head(body)
  defp type_head({:app, fun, _}), do: type_head(fun)
  defp type_head({:var, name}), do: name
  defp type_head(:empty), do: :empty
  defp type_head({:idt, _, _, _}), do: :idt
  defp type_head({:prod, _, _}), do: :prod

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_dijkstra_flat_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
