#!/usr/bin/env python3
"""Fetch only the fixed public source files, never execute them.

Requires an authenticated gh CLI. The destination is a new directory;
no existing files are overwritten. Outputs hashes for corpus review.
"""
import hashlib
import pathlib
import subprocess
import sys

REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
REPO = "leanprover-community/mathlib4"
FILES = {
    "Mathlib/Algebra/AddConstMap/Basic.lean": "8ba11e0a8d3516ecb057fde8d85261ad3339fd68",
    "Mathlib/Logic/Function/Basic.lean": "946a75697da69df88eb63cc88ab26c7905c013ec",
    "Mathlib/Data/Nat/Basic.lean": "be9a842dfed55f3d81bae1bb0ca2a39e82862f0b",
    "Mathlib/Algebra/Group/Defs.lean": "5b98097924b1f95f321c938c31abef37e42e8dba",
    "LICENSE": "8dada3edaf50dbc082c9a125058f25def75e625a",
    "lean-toolchain": None,
}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fetch(destination):
    destination.mkdir(parents=True, exist_ok=False)
    for name, blob in FILES.items():
        data = subprocess.check_output(
            ["gh", "api", "-H", "Accept: application/vnd.github.raw+json",
             f"repos/{REPO}/contents/{name}?ref={REV}"],
            timeout=30,
        )
        if blob and git_blob(data) != blob:
            raise ValueError(f"Git blob mismatch: {name}")
        if name == "lean-toolchain" and data.strip() != b"leanprover/lean4:v4.35.0":
            raise ValueError("toolchain mismatch")
        out = destination / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        print(f"{hashlib.sha256(data).hexdigest()}  {name}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: fetch_sources.py NEW_DIRECTORY")
    fetch(pathlib.Path(sys.argv[1]))
