"""Execute the diagnostic visible-reference graph extractor on pinned Mathlib.

Requires a prepared local cache. No dependency acquisition or proof conversion.
"""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

from corpus import HERE, NAMES, MANIFEST, require
from run_extract import check_environment


def run_stage(command, cwd, env, out, name, seconds):
    with (out / f"{name}.log").open("wb") as stdout, (out / f"{name}.stderr").open("wb") as stderr:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                                start_new_session=True)
        try:
            code = proc.wait(timeout=seconds)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            code = 124
    (out / f"{name}.exit").write_text(f"{code}\n", encoding="utf-8")
    require(code == 0, f"{name} failed ({code}); see {out}")


def validate_graph(row):
    """Check serialized counts, membership and reachability; not a kernel."""
    result = row["result"]
    status = result["status"]
    require(status in ("VISIBLE_GRAPH", "LIMIT", "MISSING"), "unknown graph status")
    require(isinstance(row["lean_axioms"], list), "missing reference axioms")
    if status != "VISIBLE_GRAPH":
        require("graph" not in result and "axioms_agree" not in result, "partial graph accepted")
        if status == "MISSING":
            require(isinstance(result["missing"], str) and result["missing"], "missing name")
        return
    graph = result["graph"]
    rows = graph["rows"]
    require(1 <= len(rows) <= 4096 and graph["nodes"] == len(rows), "node count")
    names = {r["name"] for r in rows}
    require(len(names) == len(rows) and rows[0]["name"] == row["name"], "root/name identity")
    adjacency = {}
    count = 0
    for r in rows:
        refs = []
        for key in ("type_refs", "value_refs", "constructor_refs"):
            part = r[key]
            require(isinstance(part, list) and len(set(part)) == len(part), "duplicate edges")
            refs.extend(part)
        require(set(refs) <= names, "dangling edge")
        require(type(r["has_value"]) is bool and type(r["is_axiom"]) is bool, "row flags")
        require(r["has_value"] or not r["value_refs"], "value flag")
        adjacency[r["name"]] = refs
        count += len(refs)
    require(count == graph["edges"] and count <= 65536, "edge count")
    seen = {row["name"]}
    pending = [row["name"]]
    while pending:
        for ref in adjacency[pending.pop()]:
            if ref not in seen:
                seen.add(ref)
                pending.append(ref)
    require(seen == names, "unreachable rows")
    axioms = {r["name"] for r in rows if r["is_axiom"]}
    require(axioms == set(graph["visible_axioms"]), "visible axiom mismatch")
    require(result["axioms_agree"] is (axioms == set(row["lean_axioms"])), "axiom agreement flag")


def require_pinned_version(version):
    require("version 4.35.0," in version and
            "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, "pinned Lean version")


def read_rows(raw):
    return [json.loads(line.removeprefix("LP_CLOSURE "))
            for line in raw.read_text(encoding="utf-8").splitlines()
            if line.startswith("LP_CLOSURE ")]


def smoke(out):
    env = {**os.environ, "ELAN_TOOLCHAIN": "leanprover/lean4:v4.35.0"}
    # Resolve only the already installed pinned toolchain.
    lean = subprocess.check_output(["elan", "which", "lean"], env=env, timeout=15).decode().strip()
    version = subprocess.check_output([lean, "--version"], timeout=15).decode().strip()
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env["LEAN_PATH"] = str(out)
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "ClosureAudit.olean"),
               str(HERE / "ClosureAudit.lean")], HERE, env, out, "compile", 180)
    run_stage([lean, str(HERE / "ClosureSmoke.lean")], HERE, env, out, "smoke", 180)
    raw = out / "smoke.log"
    rows = read_rows(raw)
    require(len(rows) == 1 and rows[0]["name"] == "auditCandidate", "smoke graph")
    validate_graph(rows[0])
    require("LP_CLOSURE_SMOKE_OK" in raw.read_text(encoding="utf-8").splitlines(), "smoke marker")
    print("LP_CLOSURE_SMOKE_OK; serialized graph validated")


def run(root, out):
    _, packages, lean, version, lean_path = check_environment(root)
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(out), lean_path))}
    audit = HERE / "ClosureAudit.lean"
    extract = HERE / "ExtractClosure.lean"
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "ClosureAudit.olean"), str(audit)],
              root, env, out, "compile", 180)
    run_stage([lean, str(extract)], root, env, out, "extract", 180)
    raw = out / "extract.log"
    rows = read_rows(raw)
    require(tuple(r["name"] for r in rows) == NAMES, "fixed corpus rows")
    for row in rows:
        validate_graph(row)
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    summary = {
        "schema": "lojban-proof.mathlib-visible-closure.v1",
        "lean_version": version,
        "packages": packages,
        "manifest_sha256": digest(MANIFEST),
        "audit_sha256": digest(audit),
        "extract_sha256": digest(extract),
        "raw_sha256": digest(raw),
        "rows": [{
            "name": r["name"], "lean_axioms": r["lean_axioms"],
            "status": r["result"]["status"],
            "nodes": r["result"].get("graph", {}).get("nodes"),
            "edges": r["result"].get("graph", {}).get("edges"),
            "axioms_agree": r["result"].get("axioms_agree"),
            "missing": r["result"].get("missing"),
            "conversion": "NOT_RUN",
        } for r in rows],
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"diagnostic closure results: {len(rows)} fixed declarations")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: run_closure.py MATHLIB_CHECKOUT NEW_OUTPUT_DIRECTORY")
    if sys.argv[1] == "--smoke":
        smoke(Path(sys.argv[2]).resolve())
    else:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
