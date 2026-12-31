// Rust benchmark harness for Muro-emitted examples/dijkstra_flat.muro vs a
// hand-written binary-heap Dijkstra (std::collections::BinaryHeap over CSR).
//
// This file is appended to the unmodified Muro-emitted dijkstra_flat.rs by
// scripts/dijkstra_bench.py and compiled with explicit rustc flags
// (including -F unsafe_code).

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::time::Instant;

const INF: u64 = u64::MAX;

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn next_range(&mut self, upper: usize) -> usize {
        (self.next_u64() % (upper as u64)) as usize
    }
}

struct Graph {
    n: usize, // vertices are 1..=n
    m: usize,
    edges: Vec<(u64, u64, u64)>,
    offsets: Vec<usize>,
    adj_to: Vec<usize>,
    adj_w: Vec<u64>,
}

impl Graph {
    fn parse_dimacs(path: &str) -> Result<Self, String> {
        let file = File::open(path).map_err(|e| format!("open failed: {e}"))?;
        let reader = BufReader::with_capacity(1 << 20, file);
        let mut n: usize = 0;
        let mut expected_m: usize = 0;
        let mut edges: Vec<(u64, u64, u64)> = Vec::new();
        let mut deg: Vec<usize> = Vec::new();

        for line_res in reader.lines() {
            let line = line_res.map_err(|e| format!("read failed: {e}"))?;
            let bytes = line.as_bytes();
            if bytes.is_empty() {
                continue;
            }
            match bytes[0] {
                b'c' => continue,
                b'p' => {
                    let mut it = line.split_whitespace();
                    let _p = it.next();
                    let _sp = it.next();
                    n = it
                        .next()
                        .ok_or("missing n in p line")?
                        .parse::<usize>()
                        .map_err(|e| format!("bad n: {e}"))?;
                    expected_m = it
                        .next()
                        .ok_or("missing m in p line")?
                        .parse::<usize>()
                        .map_err(|e| format!("bad m: {e}"))?;
                    edges.reserve(expected_m);
                    deg = vec![0usize; n + 1];
                }
                b'a' => {
                    let mut it = line.split_whitespace();
                    let _a = it.next();
                    let u: usize = it
                        .next()
                        .ok_or("missing u")?
                        .parse()
                        .map_err(|e| format!("bad u: {e}"))?;
                    let v: usize = it
                        .next()
                        .ok_or("missing v")?
                        .parse()
                        .map_err(|e| format!("bad v: {e}"))?;
                    let w: u64 = it
                        .next()
                        .ok_or("missing w")?
                        .parse()
                        .map_err(|e| format!("bad w: {e}"))?;
                    if u > n || v > n {
                        return Err(format!("vertex out of range: {u} -> {v} (n={n})"));
                    }
                    edges.push((u as u64, v as u64, w));
                    deg[u] += 1;
                }
                _ => continue,
            }
        }

        let m = edges.len();
        let mut offsets = vec![0usize; n + 2];
        for i in 1..=n {
            offsets[i + 1] = offsets[i] + deg[i];
        }
        let mut cursor = offsets.clone();
        let mut adj_to = vec![0usize; m];
        let mut adj_w = vec![0u64; m];
        for &(u, v, w) in &edges {
            let ui = u as usize;
            let pos = cursor[ui];
            adj_to[pos] = v as usize;
            adj_w[pos] = w;
            cursor[ui] = pos + 1;
        }

        Ok(Self {
            n,
            m,
            edges,
            offsets,
            adj_to,
            adj_w,
        })
    }

    fn has_edge(&self, u: usize, v: usize, w: u64) -> bool {
        if u > self.n || v > self.n {
            return false;
        }
        let start = self.offsets[u];
        let end = self.offsets[u + 1];
        for idx in start..end {
            if self.adj_to[idx] == v && self.adj_w[idx] == w {
                return true;
            }
        }
        false
    }
}

fn baseline_dijkstra_dist(g: &Graph, src: usize) -> Vec<u64> {
    let mut dist = vec![INF; g.n + 1];
    let mut heap: BinaryHeap<Reverse<(u64, usize)>> = BinaryHeap::new();
    dist[src] = 0;
    heap.push(Reverse((0, src)));

    while let Some(Reverse((d, u))) = heap.pop() {
        if d > dist[u] {
            continue;
        }
        let start = g.offsets[u];
        let end = g.offsets[u + 1];
        for idx in start..end {
            let v = g.adj_to[idx];
            let nd = d.saturating_add(g.adj_w[idx]);
            if nd < dist[v] {
                dist[v] = nd;
                heap.push(Reverse((nd, v)));
            }
        }
    }
    dist
}

struct BaselineRouteTable {
    dist: Vec<u64>,
    pred_node: Vec<usize>,
    pred_weight: Vec<u64>,
}

fn baseline_dijkstra_routes(g: &Graph, src: usize) -> BaselineRouteTable {
    let mut dist = vec![INF; g.n + 1];
    let mut pred_node = vec![usize::MAX; g.n + 1];
    let mut pred_weight = vec![0u64; g.n + 1];
    let mut heap: BinaryHeap<Reverse<(u64, usize)>> = BinaryHeap::new();
    dist[src] = 0;
    heap.push(Reverse((0, src)));

    while let Some(Reverse((d, u))) = heap.pop() {
        if d > dist[u] {
            continue;
        }
        let start = g.offsets[u];
        let end = g.offsets[u + 1];
        for idx in start..end {
            let v = g.adj_to[idx];
            let w = g.adj_w[idx];
            let nd = d.saturating_add(w);
            if nd < dist[v] {
                dist[v] = nd;
                pred_node[v] = u;
                pred_weight[v] = w;
                heap.push(Reverse((nd, v)));
            }
        }
    }
    BaselineRouteTable {
        dist,
        pred_node,
        pred_weight,
    }
}

fn baseline_reconstruct_route(
    tbl: &BaselineRouteTable,
    src: usize,
    dst: usize,
) -> Option<Vec<(usize, usize, u64)>> {
    if tbl.dist[dst] == INF {
        return None;
    }
    let mut rev = Vec::new();
    let mut cur = dst;
    while cur != src {
        let p = tbl.pred_node[cur];
        assert!(p != usize::MAX, "missing predecessor on reachable node");
        rev.push((p, cur, tbl.pred_weight[cur]));
        cur = p;
    }
    rev.reverse();
    Some(rev)
}

fn verify_path_edges(
    g: &Graph,
    src: usize,
    dst: usize,
    want_dist: u64,
    hops: &[(usize, usize, u64)],
) -> Result<(), String> {
    if src == dst && !hops.is_empty() {
        return Err(format!(
            "expected empty path for src==dst=={src}, got {} hops",
            hops.len()
        ));
    }
    let mut cur = src;
    let mut sum = 0u64;
    for &(a, b, w) in hops {
        if a != cur {
            return Err(format!("broken hop {a}->{b} (expected from {cur})"));
        }
        if !g.has_edge(a, b, w) {
            return Err(format!("edge ({a}, {b}, {w}) not found in graph"));
        }
        cur = b;
        sum = sum.checked_add(w).ok_or("weight overflow")?;
    }
    if cur != dst {
        return Err(format!("path ended at {cur}, expected {dst}"));
    }
    if sum != want_dist {
        return Err(format!("summed weight {sum} != expected {want_dist}"));
    }
    Ok(())
}

fn muro_build_flat_buffers(g: &Graph) -> FlatResult {
    let n_buf = g.n + 1;
    let m = g.m;
    let mut off = vec![0u64; n_buf + 1];
    for &(u, _, _) in &g.edges {
        off[u as usize + 1] += 1;
    }
    for i in 0..n_buf {
        off[i + 1] += off[i];
    }
    let mut cur = off.clone();
    let mut adj_to = vec![0u64; m];
    let mut adj_w = vec![0u64; m];
    for &(u, v, w) in &g.edges {
        let pos = cur[u as usize] as usize;
        adj_to[pos] = v;
        adj_w[pos] = w;
        cur[u as usize] += 1;
    }
    flatResult(
        off,
        adj_to,
        adj_w,
        vec![0u64; n_buf],
        vec![0u8; n_buf],
        vec![0u64; n_buf],
        vec![0u64; n_buf],
        vec![0u64; m + 1],
        vec![0u64; m + 1],
    )
}

fn muro_run_csr(st: FlatResult, n_buf: u64, m: u64, src: u64) -> FlatResult {
    match st {
        FlatResult::flatResult(off, to, w, dist, state, pn, pw, hd, hn) => {
            dijkstraFlatCSR(n_buf, m, src, off, to, w, dist, state, pn, pw, hd, hn)
        }
    }
}

fn muro_unwrap_dist(out: FlatDistOut) -> (Maybe, FlatResult) {
    match ::std::sync::Arc::try_unwrap(out.0) {
        Ok(muro__node_FlatDistOut::flatDistOut(m, st)) => (m, st),
        Err(_) => panic!("expected unique Arc for FlatDistOut"),
    }
}

fn muro_unwrap_route(out: FlatRouteOut) -> (RouteResult, FlatResult) {
    match ::std::sync::Arc::try_unwrap(out.0) {
        Ok(muro__node_FlatRouteOut::flatRouteOut(r, st)) => (r, st),
        Err(_) => panic!("expected unique Arc for FlatRouteOut"),
    }
}

fn muro_decode_maybe_nat(m: &Maybe) -> Option<u64> {
    match &*m.0 {
        muro__node_Maybe::nothing => None,
        muro__node_Maybe::just(v) => Some(muro__reveal::<muro__Nat>(v.clone())),
    }
}

fn muro_decode_edge_list(xs: &List) -> Vec<(usize, usize, u64)> {
    let mut out = Vec::new();
    let mut cur = xs.clone();
    loop {
        match &*cur.0 {
            muro__node_List::nil => break,
            muro__node_List::cons(head, tail) => {
                let e: Edge = muro__reveal(head.clone());
                let u = edgeFrom(e.clone()) as usize;
                let v = edgeTo(e.clone()) as usize;
                let w = edgeWeight(e);
                out.push((u, v, w));
                cur = tail.clone();
            }
        }
    }
    out
}

fn stats_ms(vals: &[f64]) -> (f64, f64, f64) {
    if vals.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    let mut s = vals.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = s.len() / 2;
    let med = if s.len() % 2 == 1 {
        s[mid]
    } else {
        0.5 * (s[mid - 1] + s[mid])
    };
    (med, s[0], s[s.len() - 1])
}

fn fnv1a_mix(mut h: u64, v: u64) -> u64 {
    for b in v.to_le_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage: bench_flat_rust <gr_path> [--seed N] [--sources S] [--targets T] [--repeats R] [--mode baseline|muro|both]"
        );
        std::process::exit(2);
    }
    let gr_path = &args[1];
    let mut seed: u64 = 20260514;
    let mut num_sources: usize = 20;
    let mut num_targets: usize = 10;
    let mut repeats: usize = 5;
    let mut mode = String::from("both");

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                i += 1;
                seed = args[i].parse().expect("bad seed");
            }
            "--sources" => {
                i += 1;
                num_sources = args[i].parse().expect("bad sources");
            }
            "--targets" => {
                i += 1;
                num_targets = args[i].parse().expect("bad targets");
            }
            "--repeats" => {
                i += 1;
                repeats = args[i].parse().expect("bad repeats");
            }
            "--mode" => {
                i += 1;
                mode = args[i].clone();
            }
            "--arena-mb" => {
                i += 1;
            }
            other => {
                eprintln!("unknown option: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let t_parse = Instant::now();
    let g = Graph::parse_dimacs(gr_path).expect("failed to parse DIMACS graph");
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;

    let mut rng = SplitMix64::new(seed);
    let mut sources = Vec::with_capacity(num_sources);
    while sources.len() < num_sources && sources.len() < g.n {
        let s = rng.next_range(g.n) + 1;
        if !sources.contains(&s) {
            sources.push(s);
        }
    }
    let mut target_sets: Vec<Vec<usize>> = Vec::with_capacity(sources.len());
    for (si, &s) in sources.iter().enumerate() {
        let mut ts = Vec::with_capacity(num_targets);
        if si == 0 && num_targets > 0 {
            ts.push(s);
        }
        while ts.len() < num_targets {
            ts.push(rng.next_range(g.n) + 1);
        }
        target_sets.push(ts);
    }

    let run_baseline = mode == "baseline" || mode == "both";
    let run_muro = mode == "muro" || mode == "both";

    let mut base_dist_times = Vec::new();
    let mut base_routes_times = Vec::new();
    let mut base_recon_times = Vec::new();
    let mut base_ref_dists: Vec<Vec<u64>> = Vec::new();
    let mut pairs_checked: usize = 0;
    let mut reachable_pairs: usize = 0;
    let mut unreachable_pairs: usize = 0;
    let mut base_routes_verified: usize = 0;
    let mut base_total_hops: usize = 0;
    let mut dist_checksum: u64 = 0xcbf29ce484222325;

    if run_baseline {
        if !sources.is_empty() {
            let _ = baseline_dijkstra_dist(&g, sources[0]);
        }
        for (si, &s) in sources.iter().enumerate() {
            let mut last_dist = Vec::new();
            for rep in 0..repeats {
                let t0 = Instant::now();
                let d = baseline_dijkstra_dist(&g, s);
                let dt = t0.elapsed().as_secs_f64() * 1000.0;
                base_dist_times.push(dt);
                if rep == 0 {
                    last_dist = d;
                }
            }
            for rep in 0..repeats {
                let t0 = Instant::now();
                let tbl = baseline_dijkstra_routes(&g, s);
                let dt = t0.elapsed().as_secs_f64() * 1000.0;
                base_routes_times.push(dt);
                if rep == 0 {
                    for &t in &target_sets[si] {
                        assert_eq!(tbl.dist[t], last_dist[t], "baseline dist mismatch");
                        let t_r = Instant::now();
                        let route = baseline_reconstruct_route(&tbl, s, t);
                        let dt_r = t_r.elapsed().as_secs_f64() * 1000.0;
                        base_recon_times.push(dt_r);
                        dist_checksum = fnv1a_mix(dist_checksum, s as u64);
                        dist_checksum = fnv1a_mix(dist_checksum, t as u64);
                        dist_checksum = fnv1a_mix(dist_checksum, tbl.dist[t]);
                        pairs_checked += 1;
                        match route {
                            None => unreachable_pairs += 1,
                            Some(hops) => {
                                reachable_pairs += 1;
                                verify_path_edges(&g, s, t, tbl.dist[t], &hops)
                                    .expect("baseline route invalid");
                                base_routes_verified += 1;
                                base_total_hops += hops.len();
                            }
                        }
                    }
                }
            }
            base_ref_dists.push(last_dist);
        }
    }

    let mut muro_convert_ms: f64 = 0.0;
    let mut muro_flat_times = Vec::new();
    let mut muro_recon_times = Vec::new();
    let mut muro_pairs_matched: usize = 0;
    let mut muro_routes_verified: usize = 0;
    let mut muro_total_hops: usize = 0;
    let mut muro_dist_checksum: u64 = 0xcbf29ce484222325;

    if run_muro {
        let n_buf = (g.n + 1) as u64;
        let m_u64 = g.m as u64;

        let t_conv = Instant::now();
        let mut flat_st = muro_build_flat_buffers(&g);
        muro_convert_ms = t_conv.elapsed().as_secs_f64() * 1000.0;

        // Warmup run on first source.
        if !sources.is_empty() {
            flat_st = muro_run_csr(flat_st, n_buf, m_u64, sources[0] as u64);
        }

        for (si, &s) in sources.iter().enumerate() {
            for rep in 0..repeats {
                let t0 = Instant::now();
                flat_st = muro_run_csr(flat_st, n_buf, m_u64, s as u64);
                let dt = t0.elapsed().as_secs_f64() * 1000.0;
                muro_flat_times.push(dt);

                if rep == 0 {
                    for &t in &target_sets[si] {
                        let (got_m, st1) = muro_unwrap_dist(flatDistOf(t as u64, flat_st));
                        let got_d = muro_decode_maybe_nat(&got_m);

                        let t_r = Instant::now();
                        let (res, st2) =
                            muro_unwrap_route(flatRouteOf(n_buf, s as u64, t as u64, st1));
                        let dt_r = t_r.elapsed().as_secs_f64() * 1000.0;
                        muro_recon_times.push(dt_r);
                        flat_st = st2;

                        let encoded_d = got_d.unwrap_or(INF);
                        muro_dist_checksum = fnv1a_mix(muro_dist_checksum, s as u64);
                        muro_dist_checksum = fnv1a_mix(muro_dist_checksum, t as u64);
                        muro_dist_checksum = fnv1a_mix(muro_dist_checksum, encoded_d);

                        if run_baseline {
                            let want = if base_ref_dists[si][t] == INF {
                                None
                            } else {
                                Some(base_ref_dists[si][t])
                            };
                            assert_eq!(
                                got_d, want,
                                "Muro flatDistOf mismatch on src={s} dst={t}: got={got_d:?} want={want:?}"
                            );
                        } else {
                            pairs_checked += 1;
                            if got_d.is_none() {
                                unreachable_pairs += 1;
                            } else {
                                reachable_pairs += 1;
                            }
                        }

                        match (&*res.0, got_d) {
                            (muro__node_RouteResult::noRoute, None) => {
                                muro_pairs_matched += 1;
                            }
                            (muro__node_RouteResult::routeFound(d, edges), Some(wd)) => {
                                assert_eq!(*d, wd, "Muro flatRouteOf dist mismatch on {s}->{t}");
                                let pw = pathWeight(edges.clone());
                                assert_eq!(pw, wd, "Muro pathWeight mismatch on {s}->{t}");
                                let hops = muro_decode_edge_list(edges);
                                verify_path_edges(&g, s, t, wd, &hops)
                                    .expect("Muro flat returned route invalid");
                                muro_pairs_matched += 1;
                                muro_routes_verified += 1;
                                muro_total_hops += hops.len();
                            }
                            _ => panic!("Muro flat route reachability mismatch on {s}->{t}"),
                        }
                    }
                }
            }
        }
        if !run_baseline {
            dist_checksum = muro_dist_checksum;
        } else {
            assert_eq!(
                dist_checksum, muro_dist_checksum,
                "baseline vs muro flat checksum mismatch"
            );
        }
    }

    let (bd_med, bd_min, bd_max) = stats_ms(&base_dist_times);
    let (br_med, br_min, br_max) = stats_ms(&base_routes_times);
    let (bq_med, bq_min, bq_max) = stats_ms(&base_recon_times);
    let (mf_med, mf_min, mf_max) = stats_ms(&muro_flat_times);
    let (mq_med, mq_min, mq_max) = stats_ms(&muro_recon_times);

    println!(
        "{{\"lang\":\"rust\",\"variant\":\"flat\",\"mode\":\"{}\",\"nodes\":{},\"arcs\":{},\"seed\":{},\"sources\":{},\"targets_per_source\":{},\"repeats\":{},\"parse_ms\":{:.4},\"muro_convert_ms\":{:.4},\"pairs_checked\":{},\"reachable_pairs\":{},\"unreachable_pairs\":{},\"dist_checksum\":\"{:016x}\",\"baseline_dist_ms\":{{\"median\":{:.4},\"min\":{:.4},\"max\":{:.4},\"samples\":{}}},\"baseline_routes_ms\":{{\"median\":{:.4},\"min\":{:.4},\"max\":{:.4},\"samples\":{}}},\"baseline_route_query_ms\":{{\"median\":{:.6},\"min\":{:.6},\"max\":{:.6},\"samples\":{}}},\"baseline_routes_verified\":{},\"baseline_total_hops\":{},\"muro_flat_ms\":{{\"median\":{:.4},\"min\":{:.4},\"max\":{:.4},\"samples\":{}}},\"muro_route_query_ms\":{{\"median\":{:.6},\"min\":{:.6},\"max\":{:.6},\"samples\":{}}},\"muro_pairs_matched\":{},\"muro_routes_verified\":{},\"muro_total_hops\":{}}}",
        mode,
        g.n,
        g.m,
        seed,
        sources.len(),
        num_targets,
        repeats,
        parse_ms,
        muro_convert_ms,
        pairs_checked,
        reachable_pairs,
        unreachable_pairs,
        dist_checksum,
        bd_med, bd_min, bd_max, base_dist_times.len(),
        br_med, br_min, br_max, base_routes_times.len(),
        bq_med, bq_min, bq_max, base_recon_times.len(),
        base_routes_verified,
        base_total_hops,
        mf_med, mf_min, mf_max, muro_flat_times.len(),
        mq_med, mq_min, mq_max, muro_recon_times.len(),
        muro_pairs_matched,
        muro_routes_verified,
        muro_total_hops
    );
}
