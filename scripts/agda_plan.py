#!/usr/bin/env python3
"""Plan the Agda modules `make agda` checks.

`make agda` with no `-j` runs the `agda-safe` and `agda-all` recipes one
process at a time. This script reads those recipes and the `open import`
and `import` lines under `agda/`.

`check` fails when a `.agda` file under `agda/` is not one of those
recipes and is not imported, directly or indirectly, by one of them.
That file would be left out of the default build.

`rules` writes one make target per file. A target depends on the local
modules it imports. Modules of the Soundness development
(`agda/Muro/Soundness.agda` and everything under `agda/Muro/Soundness/`)
are also chained, so at most one of them runs at a time.

Every module also waits for `agda-warmup`. That target checks one
generated module (`warmup` prints it) that imports every module from
outside `agda/` that the project imports: the standard library and
`Agda.Builtin`. Those modules have no target of their own, so without
the warm-up two processes with an empty cache could each compile the
same one and write the same interface file. After it, they only read.

The script does not run Agda.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from collections import defaultdict


class PlanError(Exception):
    pass


ENTRY_RE = re.compile(r"^\t\$\(AGDA\) \$\(AFLAGS\) --safe (agda/\S+\.agda)\s*$")
IMPORT_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|abstract|public)[ \t]+)*(?:open[ \t]+)?"
    r"import[ \t]+([A-Za-z_][A-Za-z0-9_'.′]*)"
)
MODULE_RE = re.compile(r"(?m)^module[ \t]+([A-Za-z_][A-Za-z0-9_'.′]*)\b")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("cmd", choices=("check", "entries", "rules", "heavy", "warmup"))
    args = parser.parse_args(argv)
    try:
        plan = build_plan(os.path.abspath(args.root))
    except PlanError as exc:
        print(exc, file=sys.stderr)
        return 1
    if args.cmd == "check":
        return 0
    if args.cmd == "entries":
        for path in plan["entries"]:
            print(path)
        return 0
    if args.cmd == "warmup":
        sys.stdout.write(render_warmup(plan))
        return 0
    if args.cmd == "heavy":
        for path in plan["heavy"]:
            print(path)
        return 0
    sys.stdout.write(render_rules(plan))
    return 0


def build_plan(root: str) -> dict:
    files = agda_files(root)
    file_set = set(files)
    if not files:
        raise PlanError(f"no .agda files under {os.path.join(root, 'agda')}")
    entries = serial_entries(os.path.join(root, "Makefile"))
    missing = [path for path in entries if path not in file_set]
    if missing:
        raise PlanError(
            "serial recipe names a file that is not under agda/:\n"
            + "\n".join(f"  {path}" for path in missing)
        )
    deps: dict[str, set[str]] = {}
    external: set[str] = set()
    for path in files:
        deps[path], outside = imports_of(root, path, file_set)
        external |= outside
    cycle = cyclic(files, deps)
    if cycle:
        raise PlanError(
            "import cycle involves:\n" + "\n".join(f"  {path}" for path in cycle)
        )
    reached = reachable(entries, deps)
    orphans = sorted(file_set - reached)
    if orphans:
        raise PlanError(
            "these modules are not reachable from the make agda recipes, "
            "so they would be left out of the default build:\n"
            + "\n".join(f"  {path}" for path in orphans)
            + "\nImport one from a module those recipes check, or add it "
            "to the agda-safe or agda-all recipe."
        )
    order = topo(files, deps)
    heavy = [path for path in order if is_heavy(path)]
    return {
        "entries": entries,
        "files": files,
        "deps": deps,
        "heavy": heavy,
        "external": sorted(external),
    }


def agda_files(root: str) -> list[str]:
    base = os.path.join(root, "agda")
    found: list[str] = []
    if not os.path.isdir(base):
        return found
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = sorted(name for name in dirnames if name != "_build")
        for name in sorted(filenames):
            if name.endswith(".agda"):
                full = os.path.join(dirpath, name)
                found.append(os.path.relpath(full, root).replace(os.sep, "/"))
    return found


def serial_entries(makefile: str) -> list[str]:
    try:
        text = open(makefile, encoding="utf-8").read()
    except OSError as exc:
        raise PlanError(f"cannot read {makefile}: {exc}") from exc
    lines = text.splitlines()
    entries: list[str] = []
    index = 0
    while index < len(lines):
        if lines[index] in ("agda-safe:", "agda-all:"):
            index += 1
            while index < len(lines) and lines[index].startswith("\t"):
                match = ENTRY_RE.match(lines[index])
                if not match:
                    raise PlanError(
                        "Makefile recipe is not an Agda entry: "
                        + lines[index]
                    )
                entries.append(match.group(1))
                index += 1
            continue
        index += 1
    if not entries:
        raise PlanError(
            "no serial Agda entries found in the agda-safe and agda-all recipes"
        )
    seen: set[str] = set()
    for path in entries:
        if path in seen:
            raise PlanError(f"serial recipes list {path} more than once")
        seen.add(path)
    return entries


def imports_of(
    root: str, path: str, file_set: set[str]
) -> tuple[set[str], set[str]]:
    full = os.path.join(root, path)
    try:
        text = open(full, encoding="utf-8").read()
    except OSError as exc:
        raise PlanError(f"cannot read {path}: {exc}") from exc
    body = strip_comments(text)
    declared = MODULE_RE.search(body)
    expect = path[len("agda/") : -len(".agda")].replace("/", ".")
    if declared is None or declared.group(1) != expect:
        got = declared.group(1) if declared else "no module line"
        raise PlanError(f"{path} declares {got}, expected module {expect}")
    deps: set[str] = set()
    outside: set[str] = set()
    for match in IMPORT_RE.finditer(body):
        name = match.group(1)
        if name != "Muro" and not name.startswith("Muro."):
            outside.add(name)
            continue
        imported = "agda/" + "/".join(name.split(".")) + ".agda"
        if imported not in file_set:
            raise PlanError(f"{path} imports {name}, and {imported} is not a file")
        if imported == path:
            raise PlanError(f"{path} imports itself")
        deps.add(imported)
    return deps, outside


def strip_comments(text: str) -> str:
    out: list[str] = []
    index = 0
    length = len(text)
    while index < length:
        if text.startswith("{-", index):
            depth = 1
            index += 2
            while index < length and depth:
                if text.startswith("{-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-}", index):
                    depth -= 1
                    index += 2
                else:
                    if text[index] == "\n":
                        out.append("\n")
                    index += 1
            continue
        if text.startswith("--", index):
            while index < length and text[index] != "\n":
                index += 1
            continue
        out.append(text[index])
        index += 1
    return "".join(out)


def reachable(entries: list[str], deps: dict[str, set[str]]) -> set[str]:
    seen = set(entries)
    stack = list(entries)
    while stack:
        path = stack.pop()
        for dep in deps.get(path, ()):
            if dep not in seen:
                seen.add(dep)
                stack.append(dep)
    return seen


def cyclic(files: list[str], deps: dict[str, set[str]]) -> list[str]:
    order = topo(files, deps)
    if len(order) == len(files):
        return []
    ordered = set(order)
    return sorted(path for path in files if path not in ordered)


def topo(files: list[str], deps: dict[str, set[str]]) -> list[str]:
    incoming = {path: set(deps.get(path, ())) for path in files}
    waiters: dict[str, set[str]] = defaultdict(set)
    for path, needed in incoming.items():
        for dep in needed:
            waiters[dep].add(path)
    ready = sorted(path for path, needed in incoming.items() if not needed)
    order: list[str] = []
    while ready:
        path = ready.pop(0)
        order.append(path)
        for waiter in sorted(waiters[path]):
            incoming[waiter].discard(path)
            if not incoming[waiter] and waiter not in order and waiter not in ready:
                insert_sorted(ready, waiter)
    return order


def insert_sorted(items: list[str], value: str) -> None:
    lo = 0
    hi = len(items)
    while lo < hi:
        mid = (lo + hi) // 2
        if items[mid] < value:
            lo = mid + 1
        else:
            hi = mid
    items.insert(lo, value)


def is_heavy(path: str) -> bool:
    return path == "agda/Muro/Soundness.agda" or path.startswith(
        "agda/Muro/Soundness/"
    )


WARMUP_TARGET = "agda-warmup"
WARMUP_DIR = ".agda-warmup"
WARMUP_FILE = WARMUP_DIR + "/Warmup.agda"


def render_warmup(plan: dict) -> str:
    lines = [
        "-- Generated by scripts/agda_plan.py. Do not edit.",
        "-- Imports every module from outside agda/ that the project imports,",
        "-- so each is checked once, before any parallel job starts.",
        "module Warmup where",
        "",
    ]
    lines += [f"import {name}" for name in plan["external"]]
    return "\n".join(lines) + "\n"


def target_name(path: str) -> str:
    module = path[len("agda/") : -len(".agda")].replace("/", ".")
    return "agda-unit-" + module


def render_rules(plan: dict) -> str:
    deps: dict[str, set[str]] = plan["deps"]
    heavy: list[str] = plan["heavy"]
    previous: dict[str, str] = {}
    for earlier, later in zip(heavy, heavy[1:]):
        previous[later] = earlier
    lines = [
        "# Generated by scripts/agda_plan.py. Do not edit.",
        "# Each target is one module. Prerequisites are the local modules",
        "# it imports. The Soundness development is a serial lane: at most",
        "# one of those targets runs at a time.",
        "# Lane:",
    ]
    if heavy:
        for path in heavy:
            lines.append(f"#   {path}")
    else:
        lines.append("#   (none)")
    lines.append("AGDA_PARALLEL_GOALS := \\")
    goals = [target_name(path) for path in plan["entries"]]
    for index, goal in enumerate(goals):
        slash = " \\" if index < len(goals) - 1 else ""
        lines.append(f"\t{goal}{slash}")
    lines.append("")
    # Every unit is phony. The recipe checks the module; it does not
    # write a stamp, so a later `make -j` checks it again.
    names = [WARMUP_TARGET] + [target_name(path) for path in plan["files"]]
    lines.append(".PHONY: \\")
    for index, name in enumerate(names):
        slash = " \\" if index < len(names) - 1 else ""
        lines.append(f"\t{name}{slash}")
    lines.append("")
    # Emit every file, dependencies first, so a reader sees the same order
    # the scheduler is allowed to start.
    lines.append(WARMUP_TARGET + ":")
    lines.append(f"\t$(AGDA) $(AFLAGS) --safe -i {WARMUP_DIR} {WARMUP_FILE}")
    lines.append("")
    emitted = topo(plan["files"], deps)
    for path in emitted:
        preds = [WARMUP_TARGET] + sorted(target_name(dep) for dep in deps[path])
        lane = previous.get(path)
        if lane is not None:
            lane_target = target_name(lane)
            if lane_target not in preds:
                preds.append(lane_target)
        target = target_name(path)
        if preds:
            lines.append(target + ": " + " ".join(preds))
        else:
            lines.append(target + ":")
        lines.append(f"\t$(AGDA) $(AFLAGS) --safe {path}")
        lines.append("")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
