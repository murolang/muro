#!/usr/bin/env python3
"""Reproducible DIMACS 9th Implementation Challenge benchmark for examples/dijkstra.muro.

Emits examples/dijkstra.muro to Rust and C using Muro's emitters, compiles the
unmodified emitted code alongside hand-written binary-heap Dijkstra baselines
in the same languages, downloads and caches DIMACS 9th Challenge road graphs
outside the repository, checks exact distance agreement and returned route
validity on deterministic random (source, target) pairs, and reports median
timings separating parsing and input conversion from algorithm time.
"""

from __future__ import annotations

import argparse
import collections
import gzip
import hashlib
import json
import os
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
HARNESS_DIR = Path(__file__).resolve().parent / "dijkstra_bench"
DEFAULT_SEED = 20260514

DATASETS: dict[str, dict[str, Any]] = {
    "NY": {
        "name": "USA-road-d.NY",
        "filename": "USA-road-d.NY.gr.gz",
        "gr_name": "USA-road-d.NY.gr",
        "urls": [
            "https://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.NY.gr.gz",
            "https://web.archive.org/web/20260505164342id_/https://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.NY.gr.gz",
        ],
        "gz_sha256": "7b2446c7ffe6179efbc42af6812448e8cb782f12968ca2bb1d50d979343056d4",
        "gr_sha256": "37f5b3eff82330850466956b6c036a8ab8551512bdc7509edca1d4c6cf943fa3",
    },
    "BAY": {
        "name": "USA-road-d.BAY",
        "filename": "USA-road-d.BAY.gr.gz",
        "gr_name": "USA-road-d.BAY.gr",
        "urls": [
            "https://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.BAY.gr.gz",
            "https://web.archive.org/web/20240122163700id_/http://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.BAY.gr.gz",
        ],
        "gz_sha256": None,
        "gr_sha256": None,
    },
    "CAL": {
        "name": "USA-road-d.CAL",
        "filename": "USA-road-d.CAL.gr.gz",
        "gr_name": "USA-road-d.CAL.gr",
        "urls": [
            "https://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.CAL.gr.gz",
            "https://web.archive.org/web/20240122162928id_/http://www.diag.uniroma1.it/challenge9/data/USA-road-d/USA-road-d.CAL.gr.gz",
        ],
        "gz_sha256": "bb79eba9185ae399f2d885c4d71ca7e42d39787d9eee66b9bf579e5d747f0d76",
        "gr_sha256": "009c1395342fcdc7dc28e8b5785fd56d24999deec0571f8a8ab5a6ef02c32ee4",
    },
}

RUST_LIB_FLAGS = [
    "--edition",
    "2021",
    "--crate-type",
    "lib",
    "-C",
    "opt-level=3",
    "-F",
    "unsafe_code",
    "-D",
    "warnings",
]
RUST_BIN_FLAGS = ["--edition", "2021", "-C", "opt-level=3"]
C_FLAGS = [
    "-std=c11",
    "-O3",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Dmuro__ALLOC=muro_bench_alloc",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_cmd_capture(cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"command failed (exit {proc.returncode}): {' '.join(cmd)}\n{proc.stdout}"
        )
    return proc.stdout.strip()


def machine_info() -> dict[str, Any]:
    info: dict[str, Any] = {
        "os": platform.system(),
        "os_release": platform.release(),
        "arch": platform.machine(),
        "logical_cores": os.cpu_count(),
    }
    if platform.system() == "Darwin":
        try:
            info["cpu_model"] = run_cmd_capture(["sysctl", "-n", "machdep.cpu.brand_string"])
            mem_bytes = int(run_cmd_capture(["sysctl", "-n", "hw.memsize"]))
            info["ram_gib"] = round(mem_bytes / (1024**3), 2)
            prod = run_cmd_capture(["sw_vers", "-productName"])
            ver = run_cmd_capture(["sw_vers", "-productVersion"])
            build = run_cmd_capture(["sw_vers", "-buildVersion"])
            info["os_pretty"] = f"{prod} {ver} ({build})"
        except Exception:
            pass
    elif platform.system() == "Linux":
        try:
            with open("/proc/cpuinfo", "r", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("model name"):
                        info["cpu_model"] = line.split(":", 1)[1].strip()
                        break
            with open("/proc/meminfo", "r", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("MemTotal:"):
                        kb = int(line.split()[1])
                        info["ram_gib"] = round(kb / (1024**2), 2)
                        break
            info["os_pretty"] = f"Linux {platform.release()}"
        except Exception:
            pass

    for tool, cmd in [
        ("rustc", ["rustc", "--version"]),
        ("cc", ["cc", "--version"]),
        ("python", [sys.executable, "--version"]),
    ]:
        try:
            out = run_cmd_capture(cmd)
            info[f"{tool}_version"] = out.splitlines()[0]
        except Exception:
            info[f"{tool}_version"] = "unavailable"

    env = os.environ.copy()
    env["MISE_TRUSTED_CONFIG_PATHS"] = str(REPO_ROOT)
    try:
        out = run_cmd_capture(["elixir", "--version"], cwd=REPO_ROOT, env=env)
        lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
        info["elixir_version"] = lines[-1] if lines else out
    except Exception:
        info["elixir_version"] = "unavailable"
    return info


def download_dataset(key: str, cache_dir: Path) -> tuple[Path, dict[str, Any]]:
    meta = DATASETS[key]
    cache_dir.mkdir(parents=True, exist_ok=True)
    gz_path = cache_dir / meta["filename"]
    gr_path = cache_dir / meta["gr_name"]
    used_url = "cached"

    if not gz_path.exists():
        last_err: Exception | None = None
        for url in meta["urls"]:
            tmp_path = gz_path.with_suffix(".gz.part")
            try:
                req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=60) as resp, tmp_path.open("wb") as out:
                    shutil.copyfileobj(resp, out, length=1 << 20)
                tmp_path.replace(gz_path)
                used_url = url
                break
            except Exception as err:
                last_err = err
                if tmp_path.exists():
                    tmp_path.unlink()
        else:
            raise RuntimeError(f"failed to download {meta['name']}: {last_err}")

    gz_hash = sha256_file(gz_path)
    if meta["gz_sha256"] and gz_hash != meta["gz_sha256"]:
        raise RuntimeError(
            f"SHA-256 mismatch for {meta['filename']}: got {gz_hash}, expected {meta['gz_sha256']}"
        )

    if not gr_path.exists():
        tmp_gr = gr_path.with_suffix(".gr.part")
        with gzip.open(gz_path, "rb") as src, tmp_gr.open("wb") as dst:
            shutil.copyfileobj(src, dst, length=1 << 20)
        tmp_gr.replace(gr_path)

    gr_hash = sha256_file(gr_path)
    if meta["gr_sha256"] and gr_hash != meta["gr_sha256"]:
        raise RuntimeError(
            f"SHA-256 mismatch for {meta['gr_name']}: got {gr_hash}, expected {meta['gr_sha256']}"
        )

    nodes = 0
    arcs = 0
    with gr_path.open("r", encoding="utf-8") as f:
        for line in f:
            if line.startswith("p "):
                parts = line.split()
                nodes = int(parts[2])
                arcs = int(parts[3])
                break

    return gr_path, {
        "key": key,
        "name": meta["name"],
        "nodes": nodes,
        "arcs": arcs,
        "gz_bytes": gz_path.stat().st_size,
        "gr_bytes": gr_path.stat().st_size,
        "gz_sha256": gz_hash,
        "gr_sha256": gr_hash,
        "source": used_url,
    }


def extract_bfs_subgraph(
    gr_path: Path, out_path: Path, target_nodes: int, root: int = 1
) -> dict[str, Any]:
    """Extract a deterministic connected BFS-ball induced subgraph of a DIMACS .gr graph.

    Vertices are relabeled 1..=K in BFS discovery order, preserving every
    original directed arc whose endpoints both lie in the discovered ball.
    """
    adj: dict[int, list[tuple[int, int]]] = collections.defaultdict(list)
    with gr_path.open("r", encoding="utf-8") as f:
        for line in f:
            if line.startswith("a "):
                parts = line.split()
                u = int(parts[1])
                v = int(parts[2])
                w = int(parts[3])
                adj[u].append((v, w))

    for u in adj:
        adj[u].sort()

    order: list[int] = [root]
    index_of: dict[int, int] = {root: 1}
    q: collections.deque[int] = collections.deque([root])

    while q and len(order) < target_nodes:
        u = q.popleft()
        for v, _w in adj.get(u, ()):
            if v not in index_of:
                index_of[v] = len(order) + 1
                order.append(v)
                q.append(v)
                if len(order) >= target_nodes:
                    break

    sub_arcs: list[tuple[int, int, int]] = []
    for old_u in order:
        new_u = index_of[old_u]
        for old_v, w in adj.get(old_u, ()):
            new_v = index_of.get(old_v)
            if new_v is not None:
                sub_arcs.append((new_u, new_v, w))

    with out_path.open("w", encoding="utf-8") as out:
        out.write(
            f"c Induced BFS subgraph (root={root}, K={len(order)}) of {gr_path.name}\n"
        )
        out.write(f"p sp {len(order)} {len(sub_arcs)}\n")
        for u, v, w in sub_arcs:
            out.write(f"a {u} {v} {w}\n")

    return {
        "name": f"{gr_path.stem} BFS subgraph (N={len(order)})",
        "parent_graph": gr_path.stem,
        "bfs_root": root,
        "nodes": len(order),
        "arcs": len(sub_arcs),
        "gr_sha256": sha256_file(out_path),
    }


def emit_and_build(work_dir: Path) -> tuple[Path, Path, dict[str, Any]]:
    book_copy = work_dir / "dijkstra.muro"
    shutil.copy2(REPO_ROOT / "examples" / "dijkstra.muro", book_copy)

    env = os.environ.copy()
    env["MISE_TRUSTED_CONFIG_PATHS"] = str(REPO_ROOT)

    # Emit Rust and C via Muro's own emitters without modifying generated code.
    t0 = time.monotonic()
    run_cmd_capture(
        ["mix", "muro.emit", str(book_copy), "--backend", "rust"],
        cwd=REPO_ROOT,
        env=env,
    )
    emit_rust_ms = (time.monotonic() - t0) * 1000.0

    t0 = time.monotonic()
    run_cmd_capture(
        [
            "mix",
            "run",
            "-e",
            f'{{:ok, [_, _]}} = Muro.emit_c("{book_copy}", nif: false)',
        ],
        cwd=REPO_ROOT,
        env=env,
    )
    emit_c_ms = (time.monotonic() - t0) * 1000.0

    rs_emitted = work_dir / "dijkstra.rs"
    c_emitted = work_dir / "dijkstra.c"
    h_emitted = work_dir / "dijkstra.h"

    # Verify standalone emitted Rust compiles with -F unsafe_code -D warnings.
    rlib = work_dir / "libdijkstra.rlib"
    run_cmd_capture(["rustc", *RUST_LIB_FLAGS, str(rs_emitted), "-o", str(rlib)])

    # Build Rust benchmark binary by appending bench_rust.rs to unmodified dijkstra.rs.
    rs_combined = work_dir / "dijkstra_bench.rs"
    rs_combined.write_text(
        rs_emitted.read_text(encoding="utf-8")
        + "\n"
        + (HARNESS_DIR / "bench_rust.rs").read_text(encoding="utf-8"),
        encoding="utf-8",
    )
    rust_bin = work_dir / "bench_rust"
    t0 = time.monotonic()
    run_cmd_capture(["rustc", *RUST_BIN_FLAGS, str(rs_combined), "-o", str(rust_bin)])
    compile_rust_ms = (time.monotonic() - t0) * 1000.0

    # Build C benchmark binary against unmodified dijkstra.c and dijkstra.h.
    c_bin = work_dir / "bench_c"
    t0 = time.monotonic()
    run_cmd_capture(
        [
            "cc",
            *C_FLAGS,
            "-include",
            str(HARNESS_DIR / "bench_alloc.h"),
            "-I",
            str(work_dir),
            str(c_emitted),
            str(HARNESS_DIR / "bench_c.c"),
            "-o",
            str(c_bin),
        ]
    )
    compile_c_ms = (time.monotonic() - t0) * 1000.0

    build_meta = {
        "dijkstra_muro_sha256": sha256_file(book_copy),
        "emitted_rs_sha256": sha256_file(rs_emitted),
        "emitted_c_sha256": sha256_file(c_emitted),
        "emitted_h_sha256": sha256_file(h_emitted),
        "rust_lib_flags": " ".join(RUST_LIB_FLAGS),
        "rust_bin_flags": " ".join(RUST_BIN_FLAGS),
        "c_flags": " ".join([*C_FLAGS, "-include", "scripts/dijkstra_bench/bench_alloc.h"]),
        "emit_rust_ms": round(emit_rust_ms, 2),
        "emit_c_ms": round(emit_c_ms, 2),
        "compile_rust_ms": round(compile_rust_ms, 2),
        "compile_c_ms": round(compile_c_ms, 2),
    }
    return rust_bin, c_bin, build_meta


def run_harness(
    binary: Path,
    gr_path: Path,
    *,
    seed: int,
    sources: int,
    targets: int,
    repeats: int,
    mode: str,
    timeout_s: float,
    arena_mb: int,
) -> dict[str, Any]:
    cmd = [
        str(binary),
        str(gr_path),
        "--seed",
        str(seed),
        "--sources",
        str(sources),
        "--targets",
        str(targets),
        "--repeats",
        str(repeats),
        "--mode",
        mode,
        "--arena-mb",
        str(arena_mb),
    ]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return {
            "status": "timeout",
            "timeout_s": timeout_s,
            "wall_s": round(time.monotonic() - t0, 3),
        }

    wall_s = round(time.monotonic() - t0, 3)
    if proc.returncode == 0:
        data = json.loads(proc.stdout.strip().splitlines()[-1])
        data["status"] = "ok"
        data["wall_s"] = wall_s
        return data
    if proc.returncode == 42:
        return {
            "status": "oom_arena",
            "arena_mb": arena_mb,
            "wall_s": wall_s,
            "detail": proc.stderr.strip(),
        }
    if proc.returncode < 0:
        sig_num = -proc.returncode
        try:
            sig_name = signal.Signals(sig_num).name
        except ValueError:
            sig_name = f"SIG{sig_num}"
        return {
            "status": "signal",
            "signal": sig_name,
            "returncode": proc.returncode,
            "wall_s": wall_s,
            "detail": proc.stderr.strip()[:400],
        }
    return {
        "status": "error",
        "returncode": proc.returncode,
        "wall_s": wall_s,
        "detail": (proc.stderr.strip() or proc.stdout.strip())[:400],
    }


def format_muro_outcome(res: dict[str, Any]) -> str:
    st = res.get("status")
    if st == "ok":
        return f"ok (dist {res['muro_dist_ms']['median']:.2f} ms, routes {res['muro_routes_ms']['median']:.2f} ms)"
    if st == "timeout":
        return f"timeout (> {res['timeout_s']} s)"
    if st == "oom_arena":
        return f"arena limit exceeded (> {res['arena_mb']} MiB in {res['wall_s']} s)"
    if st == "signal":
        return f"terminated by {res['signal']} (after {res['wall_s']} s)"
    return f"error (code {res.get('returncode')}: {res.get('detail', '')})"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graphs",
        nargs="+",
        default=["NY", "CAL"],
        choices=list(DATASETS.keys()),
        help="DIMACS 9th Challenge graphs to benchmark",
    )
    parser.add_argument(
        "--subgraph-sizes",
        nargs="*",
        type=int,
        default=[100, 250, 500, 1000, 2000],
        help="BFS-induced real road subgraph node counts extracted from the first graph",
    )
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--full-sources", type=int, default=20)
    parser.add_argument("--full-targets", type=int, default=10)
    parser.add_argument("--full-repeats", type=int, default=5)
    parser.add_argument("--sub-sources", type=int, default=10)
    parser.add_argument("--sub-targets", type=int, default=10)
    parser.add_argument("--sub-repeats", type=int, default=5)
    parser.add_argument("--muro-full-timeout", type=float, default=30.0)
    parser.add_argument("--sub-timeout", type=float, default=120.0)
    parser.add_argument("--arena-mb", type=int, default=1024)
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(tempfile.gettempdir()) / "muro-dimacs9-cache",
        help="Directory outside the repository for caching DIMACS datasets",
    )
    parser.add_argument("--out-json", type=Path, default=None)
    args = parser.parse_args()

    sys_info = machine_info()
    print("=== Machine and Toolchain ===")
    print(json.dumps(sys_info, indent=2))

    with tempfile.TemporaryDirectory(prefix="muro-dijkstra-bench-") as tmp_str:
        work_dir = Path(tmp_str)
        print("\n=== Emitting and Compiling examples/dijkstra.muro (Rust and C) ===")
        rust_bin, c_bin, build_meta = emit_and_build(work_dir)
        print(json.dumps(build_meta, indent=2))

        dataset_records: dict[str, Any] = {}
        full_results: list[dict[str, Any]] = []
        gr_paths: dict[str, Path] = {}

        for gkey in args.graphs:
            print(f"\n=== Dataset: {DATASETS[gkey]['name']} ===")
            gr_path, dmeta = download_dataset(gkey, args.cache_dir)
            gr_paths[gkey] = gr_path
            dataset_records[gkey] = dmeta
            print(json.dumps(dmeta, indent=2))

            print(f"Running full-graph Rust baseline ({args.full_sources} sources x {args.full_targets} targets, {args.full_repeats} repeats)...")
            rust_base = run_harness(
                rust_bin,
                gr_path,
                seed=args.seed,
                sources=args.full_sources,
                targets=args.full_targets,
                repeats=args.full_repeats,
                mode="baseline",
                timeout_s=300.0,
                arena_mb=args.arena_mb,
            )
            assert rust_base["status"] == "ok", f"Rust full baseline failed: {rust_base}"

            print(f"Running full-graph C baseline ({args.full_sources} sources x {args.full_targets} targets, {args.full_repeats} repeats)...")
            c_base = run_harness(
                c_bin,
                gr_path,
                seed=args.seed,
                sources=args.full_sources,
                targets=args.full_targets,
                repeats=args.full_repeats,
                mode="baseline",
                timeout_s=300.0,
                arena_mb=args.arena_mb,
            )
            assert c_base["status"] == "ok", f"C full baseline failed: {c_base}"
            assert rust_base["dist_checksum"] == c_base["dist_checksum"], (
                f"Rust vs C full baseline checksum mismatch on {gkey}: "
                f"{rust_base['dist_checksum']} != {c_base['dist_checksum']}"
            )

            print(f"Running full-graph Muro-emitted Rust (1 source, timeout={args.muro_full_timeout}s)...")
            rust_muro = run_harness(
                rust_bin,
                gr_path,
                seed=args.seed,
                sources=1,
                targets=args.full_targets,
                repeats=1,
                mode="muro",
                timeout_s=args.muro_full_timeout,
                arena_mb=args.arena_mb,
            )
            print("  Muro Rust full-graph:", format_muro_outcome(rust_muro))

            print(f"Running full-graph Muro-emitted C (1 source, timeout={args.muro_full_timeout}s, arena={args.arena_mb} MiB)...")
            c_muro = run_harness(
                c_bin,
                gr_path,
                seed=args.seed,
                sources=1,
                targets=args.full_targets,
                repeats=1,
                mode="muro",
                timeout_s=args.muro_full_timeout,
                arena_mb=args.arena_mb,
            )
            print("  Muro C full-graph:", format_muro_outcome(c_muro))

            full_results.append(
                {
                    "dataset": dmeta,
                    "rust_baseline": rust_base,
                    "c_baseline": c_base,
                    "rust_muro": rust_muro,
                    "c_muro": c_muro,
                }
            )

        subgraph_results: list[dict[str, Any]] = []
        primary_key = args.graphs[0]
        primary_gr = gr_paths[primary_key]
        for size in args.subgraph_sizes:
            sub_path = work_dir / f"{primary_key}_bfs_{size}.gr"
            smeta = extract_bfs_subgraph(primary_gr, sub_path, size, root=1)
            print(
                f"\n=== Induced Subgraph: {smeta['name']} ({smeta['nodes']} nodes, {smeta['arcs']} arcs) ==="
            )
            rust_res = run_harness(
                rust_bin,
                sub_path,
                seed=args.seed,
                sources=args.sub_sources,
                targets=args.sub_targets,
                repeats=args.sub_repeats,
                mode="both",
                timeout_s=args.sub_timeout,
                arena_mb=args.arena_mb,
            )
            c_res = run_harness(
                c_bin,
                sub_path,
                seed=args.seed,
                sources=args.sub_sources,
                targets=args.sub_targets,
                repeats=args.sub_repeats,
                mode="both",
                timeout_s=args.sub_timeout,
                arena_mb=args.arena_mb,
            )
            if rust_res["status"] == "ok" and c_res["status"] == "ok":
                assert rust_res["dist_checksum"] == c_res["dist_checksum"], (
                    f"Rust vs C checksum mismatch on subgraph N={size}"
                )
                print(
                    f"  Rust: base_dist={rust_res['baseline_dist_ms']['median']:.4f} ms, "
                    f"base_routes={rust_res['baseline_routes_ms']['median']:.4f} ms, "
                    f"muro_dist={rust_res['muro_dist_ms']['median']:.3f} ms, "
                    f"muro_routes={rust_res['muro_routes_ms']['median']:.3f} ms, "
                    f"matched={rust_res['muro_pairs_matched']}/{rust_res['pairs_checked']}, "
                    f"routes_ok={rust_res['muro_routes_verified']}"
                )
                print(
                    f"  C:    base_dist={c_res['baseline_dist_ms']['median']:.4f} ms, "
                    f"base_routes={c_res['baseline_routes_ms']['median']:.4f} ms, "
                    f"muro_dist={c_res['muro_dist_ms']['median']:.3f} ms, "
                    f"muro_routes={c_res['muro_routes_ms']['median']:.3f} ms, "
                    f"matched={c_res['muro_pairs_matched']}/{c_res['pairs_checked']}, "
                    f"routes_ok={c_res['muro_routes_verified']}, "
                    f"arena_peak={c_res['muro_peak_arena_bytes'] / (1024 * 1024):.2f} MiB"
                )
            else:
                print("  Rust:", format_muro_outcome(rust_res))
                print("  C:   ", format_muro_outcome(c_res))

            subgraph_results.append(
                {
                    "subgraph": smeta,
                    "rust": rust_res,
                    "c": c_res,
                }
            )

        report = {
            "machine": sys_info,
            "build": build_meta,
            "config": {
                "seed": args.seed,
                "full_sources": args.full_sources,
                "full_targets": args.full_targets,
                "full_repeats": args.full_repeats,
                "sub_sources": args.sub_sources,
                "sub_targets": args.sub_targets,
                "sub_repeats": args.sub_repeats,
                "muro_full_timeout_s": args.muro_full_timeout,
                "sub_timeout_s": args.sub_timeout,
                "c_arena_mb": args.arena_mb,
            },
            "full_graphs": full_results,
            "subgraphs": subgraph_results,
        }

        if args.out_json:
            args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
            print(f"\nWrote JSON report to {args.out_json}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
