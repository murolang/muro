#!/usr/bin/env python3
"""Reproducible DIMACS 9th Implementation Challenge benchmark for Muro Dijkstra.

Emits examples/dijkstra_flat.muro (default --variant flat) or
examples/dijkstra.muro (--variant list) to Rust and C using Muro's emitters,
compiles the unmodified emitted code alongside hand-written binary-heap
Dijkstra baselines in the same languages, reads or caches DIMACS 9th Challenge
road graphs outside the repository, checks exact distance agreement and
returned route validity on deterministic random (source, target) pairs, and
reports median timings and peak RSS separating parsing and input conversion
from algorithm time.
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
RUST_FLAT_BIN_FLAGS = ["--edition", "2021", "-C", "opt-level=3", "-F", "unsafe_code"]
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


def run_cmd_capture(
    cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None
) -> str:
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


def loadavg_snapshot() -> list[float] | None:
    try:
        return [round(x, 2) for x in os.getloadavg()]
    except OSError:
        return None


def machine_info() -> dict[str, Any]:
    info: dict[str, Any] = {
        "os": platform.system(),
        "os_release": platform.release(),
        "arch": platform.machine(),
        "logical_cores": os.cpu_count(),
        "loadavg_start": loadavg_snapshot(),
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
    gz_path = cache_dir / meta["filename"]
    gr_path = cache_dir / meta["gr_name"]
    used_url = "cached"

    if not gr_path.exists():
        cache_dir.mkdir(parents=True, exist_ok=True)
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

        tmp_gr = gr_path.with_suffix(".gr.part")
        with gzip.open(gz_path, "rb") as src, tmp_gr.open("wb") as dst:
            shutil.copyfileobj(src, dst, length=1 << 20)
        tmp_gr.replace(gr_path)

    gz_hash = sha256_file(gz_path) if gz_path.exists() else None
    if gz_hash and meta["gz_sha256"] and gz_hash != meta["gz_sha256"]:
        raise RuntimeError(
            f"SHA-256 mismatch for {meta['filename']}: got {gz_hash}, expected {meta['gz_sha256']}"
        )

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
        "gz_bytes": gz_path.stat().st_size if gz_path.exists() else None,
        "gr_bytes": gr_path.stat().st_size,
        "gz_sha256": gz_hash,
        "gr_sha256": gr_hash,
        "source": used_url,
    }


def extract_bfs_subgraph(
    gr_path: Path, out_path: Path, target_nodes: int, root: int = 1
) -> dict[str, Any]:
    """Extract a deterministic connected BFS-ball induced subgraph of a DIMACS .gr graph."""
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


def emit_and_build(work_dir: Path, variant: str) -> tuple[Path, Path, dict[str, Any]]:
    shutil.copy2(REPO_ROOT / "examples" / "dijkstra.muro", work_dir / "dijkstra.muro")
    if variant == "flat":
        book_copy = work_dir / "dijkstra_flat.muro"
        shutil.copy2(REPO_ROOT / "examples" / "dijkstra_flat.muro", book_copy)
        stem = "dijkstra_flat"
        rust_harness = HARNESS_DIR / "bench_flat_rust.rs"
        c_harness = HARNESS_DIR / "bench_flat_c.c"
        rs_bin_flags = RUST_FLAT_BIN_FLAGS
    else:
        book_copy = work_dir / "dijkstra.muro"
        stem = "dijkstra"
        rust_harness = HARNESS_DIR / "bench_rust.rs"
        c_harness = HARNESS_DIR / "bench_c.c"
        rs_bin_flags = RUST_BIN_FLAGS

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

    rs_emitted = work_dir / f"{stem}.rs"
    c_emitted = work_dir / f"{stem}.c"
    h_emitted = work_dir / f"{stem}.h"

    # Verify standalone emitted Rust compiles with -F unsafe_code -D warnings.
    rlib = work_dir / f"lib{stem}.rlib"
    run_cmd_capture(["rustc", *RUST_LIB_FLAGS, str(rs_emitted), "-o", str(rlib)])

    # Build Rust benchmark binary by appending harness to unmodified emitted Rust.
    rs_combined = work_dir / f"{stem}_bench.rs"
    rs_combined.write_text(
        rs_emitted.read_text(encoding="utf-8")
        + "\n"
        + rust_harness.read_text(encoding="utf-8"),
        encoding="utf-8",
    )
    rust_bin = work_dir / f"bench_{variant}_rust"
    t0 = time.monotonic()
    run_cmd_capture(["rustc", *rs_bin_flags, str(rs_combined), "-o", str(rust_bin)])
    compile_rust_ms = (time.monotonic() - t0) * 1000.0

    # Build C benchmark binary against unmodified emitted C and header.
    c_bin = work_dir / f"bench_{variant}_c"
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
            str(c_harness),
            "-o",
            str(c_bin),
        ]
    )
    compile_c_ms = (time.monotonic() - t0) * 1000.0

    build_meta = {
        "variant": variant,
        "book": f"examples/{stem}.muro",
        "book_sha256": sha256_file(book_copy),
        "emitted_rs_sha256": sha256_file(rs_emitted),
        "emitted_c_sha256": sha256_file(c_emitted),
        "emitted_h_sha256": sha256_file(h_emitted),
        "rust_lib_flags": " ".join(RUST_LIB_FLAGS),
        "rust_bin_flags": " ".join(rs_bin_flags),
        "c_flags": " ".join([*C_FLAGS, "-include", "scripts/dijkstra_bench/bench_alloc.h"]),
        "emit_rust_ms": round(emit_rust_ms, 2),
        "emit_c_ms": round(emit_c_ms, 2),
        "compile_rust_ms": round(compile_rust_ms, 2),
        "compile_c_ms": round(compile_c_ms, 2),
    }
    return rust_bin, c_bin, build_meta


def wait_with_rusage(
    proc: subprocess.Popen[str], timeout_s: float
) -> tuple[int, str, str, int | None]:
    """Wait for a Popen child with timeout and return (returncode, stdout, stderr, peak_rss_bytes)."""
    deadline = time.monotonic() + timeout_s
    rusage = None
    status = None

    # Drain stdout/stderr via temporary files or communicate? Using files avoids pipe deadlock
    # while still allowing os.wait4 to collect exact child rusage.
    while True:
        pid, st, ru = os.wait4(proc.pid, os.WNOHANG)
        if pid != 0:
            status = st
            rusage = ru
            break
        if time.monotonic() >= deadline:
            proc.kill()
            _, st, ru = os.wait4(proc.pid, 0)
            raise subprocess.TimeoutExpired(proc.args, timeout_s)
        time.sleep(0.01)

    if os.WIFEXITED(status):
        rc = os.WEXITSTATUS(status)
    elif os.WIFSIGNALED(status):
        rc = -os.WTERMSIG(status)
    else:
        rc = 1

    peak_rss: int | None = None
    if rusage is not None:
        raw_rss = int(rusage.ru_maxrss)
        peak_rss = raw_rss if platform.system() == "Darwin" else raw_rss * 1024

    proc.returncode = rc
    return rc, "", "", peak_rss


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
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as out_f, tempfile.TemporaryFile(
        mode="w+", encoding="utf-8"
    ) as err_f:
        proc = subprocess.Popen(cmd, stdout=out_f, stderr=err_f, text=True)
        try:
            rc, _, _, peak_rss_bytes = wait_with_rusage(proc, timeout_s)
        except subprocess.TimeoutExpired:
            return {
                "status": "timeout",
                "timeout_s": timeout_s,
                "wall_s": round(time.monotonic() - t0, 3),
            }
        out_f.seek(0)
        err_f.seek(0)
        stdout = out_f.read()
        stderr = err_f.read()

    wall_s = round(time.monotonic() - t0, 3)
    if rc == 0:
        data = json.loads(stdout.strip().splitlines()[-1])
        data["status"] = "ok"
        data["wall_s"] = wall_s
        if peak_rss_bytes is not None:
            data["peak_rss_bytes"] = peak_rss_bytes
            data["peak_rss_mib"] = round(peak_rss_bytes / (1024 * 1024), 2)
        return data
    if rc == 42:
        return {
            "status": "oom_arena",
            "arena_mb": arena_mb,
            "wall_s": wall_s,
            "peak_rss_bytes": peak_rss_bytes,
            "detail": stderr.strip(),
        }
    if rc < 0:
        sig_num = -rc
        try:
            sig_name = signal.Signals(sig_num).name
        except ValueError:
            sig_name = f"SIG{sig_num}"
        return {
            "status": "signal",
            "signal": sig_name,
            "returncode": rc,
            "wall_s": wall_s,
            "peak_rss_bytes": peak_rss_bytes,
            "detail": stderr.strip()[:400],
        }
    return {
        "status": "error",
        "returncode": rc,
        "wall_s": wall_s,
        "peak_rss_bytes": peak_rss_bytes,
        "detail": (stderr.strip() or stdout.strip())[:400],
    }


def format_muro_outcome(res: dict[str, Any]) -> str:
    st = res.get("status")
    if st == "ok":
        rss = f", rss {res['peak_rss_mib']:.1f} MiB" if "peak_rss_mib" in res else ""
        if "muro_flat_ms" in res:
            return (
                f"ok (flat {res['muro_flat_ms']['median']:.2f} ms, "
                f"route query {res['muro_route_query_ms']['median']:.4f} ms, "
                f"conv {res['muro_convert_ms']:.2f} ms{rss})"
            )
        return (
            f"ok (dist {res['muro_dist_ms']['median']:.2f} ms, "
            f"routes {res['muro_routes_ms']['median']:.2f} ms{rss})"
        )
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
        "--variant",
        choices=["flat", "list"],
        default="flat",
        help="Muro book variant to benchmark (default: flat = examples/dijkstra_flat.muro)",
    )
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
        default=None,
        help="Optional BFS-induced subgraph node counts extracted from the first graph",
    )
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--full-sources", type=int, default=20)
    parser.add_argument("--full-targets", type=int, default=10)
    parser.add_argument("--full-repeats", type=int, default=5)
    parser.add_argument("--sub-sources", type=int, default=10)
    parser.add_argument("--sub-targets", type=int, default=10)
    parser.add_argument("--sub-repeats", type=int, default=5)
    parser.add_argument("--muro-full-timeout", type=float, default=300.0)
    parser.add_argument("--sub-timeout", type=float, default=120.0)
    parser.add_argument("--arena-mb", type=int, default=256)
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(tempfile.gettempdir()) / "muro-dimacs9-cache",
        help="Directory outside the repository for caching DIMACS datasets",
    )
    parser.add_argument("--out-json", type=Path, default=None)
    args = parser.parse_args()

    if args.subgraph_sizes is None:
        args.subgraph_sizes = [] if args.variant == "flat" else [100, 250, 500, 1000, 2000]

    sys_info = machine_info()
    print("=== Machine and Toolchain ===")
    print(json.dumps(sys_info, indent=2))

    with tempfile.TemporaryDirectory(prefix="muro-dijkstra-bench-") as tmp_str:
        work_dir = Path(tmp_str)
        print(f"\n=== Emitting and Compiling ({args.variant}) (Rust and C) ===")
        rust_bin, c_bin, build_meta = emit_and_build(work_dir, args.variant)
        print(json.dumps(build_meta, indent=2))

        dataset_records: dict[str, Any] = {}
        full_results: list[dict[str, Any]] = []
        gr_paths: dict[str, Path] = {}

        muro_full_sources = args.full_sources if args.variant == "flat" else 1
        muro_full_repeats = args.full_repeats if args.variant == "flat" else 1

        for gkey in args.graphs:
            print(f"\n=== Dataset: {DATASETS[gkey]['name']} ===")
            gr_path, dmeta = download_dataset(gkey, args.cache_dir)
            gr_paths[gkey] = gr_path
            dataset_records[gkey] = dmeta
            print(json.dumps(dmeta, indent=2))

            print(
                f"Running full-graph Rust baseline ({args.full_sources} sources x {args.full_targets} targets, {args.full_repeats} repeats)..."
            )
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
            print(
                f"  Rust baseline: dist={rust_base['baseline_dist_ms']['median']:.2f} ms, "
                f"routes={rust_base['baseline_routes_ms']['median']:.2f} ms, "
                f"rss={rust_base.get('peak_rss_mib', 0.0):.1f} MiB, "
                f"checksum={rust_base['dist_checksum']}"
            )

            print(
                f"Running full-graph C baseline ({args.full_sources} sources x {args.full_targets} targets, {args.full_repeats} repeats)..."
            )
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
            print(
                f"  C baseline:    dist={c_base['baseline_dist_ms']['median']:.2f} ms, "
                f"routes={c_base['baseline_routes_ms']['median']:.2f} ms, "
                f"rss={c_base.get('peak_rss_mib', 0.0):.1f} MiB, "
                f"checksum={c_base['dist_checksum']}"
            )

            print(
                f"Running full-graph Muro-emitted Rust ({muro_full_sources} sources x {args.full_targets} targets, {muro_full_repeats} repeats, timeout={args.muro_full_timeout}s)..."
            )
            rust_muro = run_harness(
                rust_bin,
                gr_path,
                seed=args.seed,
                sources=muro_full_sources,
                targets=args.full_targets,
                repeats=muro_full_repeats,
                mode="muro",
                timeout_s=args.muro_full_timeout,
                arena_mb=args.arena_mb,
            )
            print("  Muro Rust full-graph:", format_muro_outcome(rust_muro))
            if args.variant == "flat" and rust_muro["status"] == "ok":
                assert rust_muro["dist_checksum"] == rust_base["dist_checksum"], (
                    f"Muro Rust vs baseline checksum mismatch on {gkey}: "
                    f"{rust_muro['dist_checksum']} != {rust_base['dist_checksum']}"
                )

            print(
                f"Running full-graph Muro-emitted C ({muro_full_sources} sources x {args.full_targets} targets, {muro_full_repeats} repeats, timeout={args.muro_full_timeout}s, arena={args.arena_mb} MiB)..."
            )
            c_muro = run_harness(
                c_bin,
                gr_path,
                seed=args.seed,
                sources=muro_full_sources,
                targets=args.full_targets,
                repeats=muro_full_repeats,
                mode="muro",
                timeout_s=args.muro_full_timeout,
                arena_mb=args.arena_mb,
            )
            print("  Muro C full-graph:", format_muro_outcome(c_muro))
            if args.variant == "flat" and c_muro["status"] == "ok":
                assert c_muro["dist_checksum"] == c_base["dist_checksum"], (
                    f"Muro C vs baseline checksum mismatch on {gkey}: "
                    f"{c_muro['dist_checksum']} != {c_base['dist_checksum']}"
                )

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
                print("  Rust:", format_muro_outcome(rust_res))
                print("  C:   ", format_muro_outcome(c_res))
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

        sys_info["loadavg_end"] = loadavg_snapshot()
        report = {
            "machine": sys_info,
            "build": build_meta,
            "config": {
                "variant": args.variant,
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
