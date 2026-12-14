#!/usr/bin/env python3
"""Content hash of the sources the agreement binary is built from."""

import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def sources():
    found = []
    muro = ROOT / "agda" / "Muro"
    for path in muro.rglob("*.agda"):
        if path.name == "Soundness.agda" or "Soundness" in path.parts:
            continue
        found.append(path)
    found.append(ROOT / "scripts" / "agda-agree" / "Main.agda")
    found.sort(key=lambda path: path.relative_to(ROOT).as_posix())
    return found


def main():
    digest = hashlib.sha256()
    for path in sources():
        rel = path.relative_to(ROOT).as_posix()
        digest.update(rel.encode())
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    digest.update(b"stamp.py\0")
    digest.update(Path(__file__).read_bytes())
    print(digest.hexdigest())


if __name__ == "__main__":
    main()
