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


def object_fields(value, fields, label):
    require(type(value) is dict and set(value) == set(fields), f"{label} fields")


def name(value):
    return type(value) is str and bool(value) and "\x00" not in value


def name_list(value, label):
    require(type(value) is list and all(name(v) for v in value), f"{label} names")
    require(len(value) == len(set(value)), f"{label} duplicate names")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError(f"non-JSON numeric constant: {value}")


def decode_row(text):
    return json.loads(text, object_pairs_hook=unique_object, parse_constant=reject_constant)


def validate_graph(row):
    """Strict diagnostic record validation, not a kernel or authentication."""
    object_fields(row, ("name", "lean_axioms", "result"), "row")
    require(name(row["name"]), "root name")
    name_list(row["lean_axioms"], "Lean axioms")
    result = row["result"]
    require(type(result) is dict, "result object")
    status = result.get("status")
    require(status in ("VISIBLE_GRAPH", "LIMIT", "MISSING"), "unknown graph status")
    if status == "LIMIT":
        object_fields(result, ("status",), "limit result")
        return
    if status == "MISSING":
        object_fields(result, ("status", "missing"), "missing result")
        require(name(result["missing"]), "missing name")
        return
    object_fields(result, ("status", "graph", "axioms_agree"), "visible result")
    require(type(result["axioms_agree"]) is bool, "axiom agreement type")
    graph = result["graph"]
    object_fields(graph, ("nodes", "edges", "rows", "visible_axioms"), "graph")
    name_list(graph["visible_axioms"], "visible axioms")
    rows = graph["rows"]
    require(type(rows) is list and 1 <= len(rows) <= 4096, "row count")
    require(type(graph["nodes"]) is int and graph["nodes"] == len(rows), "node count")
    require(type(graph["edges"]) is int and 0 <= graph["edges"] <= 65536, "edge bound")
    adjacency = {}
    axioms = set()
    count = 0
    for r in rows:
        object_fields(r, ("name", "type_refs", "value_refs", "constructor_refs",
                          "has_value", "is_axiom"), "declaration")
        require(name(r["name"]) and r["name"] not in adjacency, "declaration name")
        refs = []
        for key in ("type_refs", "value_refs", "constructor_refs"):
            part = r[key]
            name_list(part, key)
            refs.extend(part)
        require(type(r["has_value"]) is bool and type(r["is_axiom"]) is bool, "row flags")
        require(r["has_value"] or not r["value_refs"], "value flag")
        require(not (r["has_value"] and r["constructor_refs"]), "constructor/value flags")
        if r["is_axiom"]:
            require(not r["has_value"] and not r["constructor_refs"], "axiom flags")
            axioms.add(r["name"])
        adjacency[r["name"]] = refs
        count += len(refs)
        require(count <= graph["edges"], "edge count")
    require(count == graph["edges"], "edge count")
    names = set(adjacency)
    require(rows[0]["name"] == row["name"], "root identity")
    require(all(set(refs) <= names for refs in adjacency.values()), "dangling edge")
    seen = {row["name"]}
    pending = [row["name"]]
    while pending:
        for ref in adjacency[pending.pop()]:
            if ref not in seen:
                seen.add(ref)
                pending.append(ref)
    require(seen == names, "unreachable rows")
    require(axioms == set(graph["visible_axioms"]), "visible axiom mismatch")
    require(result["axioms_agree"] is (axioms == set(row["lean_axioms"])), "axiom agreement flag")


def require_pinned_version(version):
    require("version 4.35.0," in version and
            "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, "pinned Lean version")


def read_rows(raw):
    return [decode_row(line.removeprefix("LP_CLOSURE "))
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


# Record a bounded inventory of compiled artifacts in the configured
# Mathlib/package search roots, not an assertion of the exact file read set.
MAX_CACHE_FILES = 50000
MAX_CACHE_BYTES = 16 * 1024**3
MAX_CACHE_ENTRIES = 200000


def cache_inventory(lean_path, max_files=MAX_CACHE_FILES, max_bytes=MAX_CACHE_BYTES,
                    max_entries=MAX_CACHE_ENTRIES):
    roots = []
    count = total = traversed = 0
    for index, directory in enumerate(lean_path.split(os.pathsep)):
        root = Path(directory)
        require(root.is_absolute() and ".." not in root.parts, "cache root")
        # Test each existing component, including ancestors. This is a
        # static-layout check, not race-free filesystem confinement.
        for component in (*reversed(root.parents), root):
            require(not component.is_symlink(), "symlink cache ancestor")
            require(not component.exists() or component.is_dir(), "non-directory cache root")
        entries = []
        pending = [root] if root.is_dir() else []
        while pending:
            current = pending.pop()
            # Count every directory entry, including irrelevant extensions.
            # scandir is streamed: do not materialize an unbounded directory.
            with os.scandir(current) as children:
                for child in children:
                    traversed += 1
                    require(traversed <= max_entries, "cache traversal limit")
                    require(not child.is_symlink(), "symlink cache entry")
                    path = Path(child.path)
                    if child.is_dir(follow_symlinks=False):
                        pending.append(path)
                        continue
                    if not child.name.endswith((".olean", ".olean.private", ".olean.server", ".ilean", ".ir")):
                        continue
                    require(child.is_file(follow_symlinks=False), "nonregular cache artifact")
                    count += 1
                    require(count <= max_files, "cache file limit")
                    digest = hashlib.sha256()
                    size = 0
                    with path.open("rb") as src:
                        while chunk := src.read(1024 * 1024):
                            size += len(chunk)
                            total += len(chunk)
                            require(total <= max_bytes, "cache byte limit")
                            digest.update(chunk)
                    entries.append({"path": path.relative_to(root).as_posix(),
                                    "bytes": size, "sha256": digest.hexdigest()})
        roots.append({"index": index, "present": root.is_dir(),
                      "files": sorted(entries, key=lambda e: e["path"])})
    require(count > 0, "empty cache inventory")
    return {"schema": "lojban-proof.cache-inventory.v1", "files": count,
            "bytes": total, "roots": roots}


def run(root, out):
    _, packages, lean, version, lean_path = check_environment(root)
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(out), lean_path))}
    audit = HERE / "ClosureAudit.lean"
    extract = HERE / "ExtractClosure.lean"
    inventory = cache_inventory(lean_path)
    inventory_path = out / "cache-inventory.json"
    inventory_path.write_text(json.dumps(inventory, indent=2) + "\n", encoding="utf-8")
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "ClosureAudit.olean"), str(audit)],
              root, env, out, "compile", 180)
    run_stage([lean, str(extract)], root, env, out, "extract", 180)
    require(cache_inventory(lean_path) == inventory, "cache inventory changed during extraction")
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
        "cache_inventory_sha256": digest(inventory_path),
        "cache_files": inventory["files"],
        "cache_bytes": inventory["bytes"],
        "runner_sha256": digest(Path(__file__)),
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
