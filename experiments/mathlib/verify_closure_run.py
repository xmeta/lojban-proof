"""Revalidate a local Mathlib closure run against raw records and fixed inputs.

This detects inconsistent saved evidence; it is not authentication,
independent execution or proof of complete dependency closure.
"""
import hashlib
import json
import re
from pathlib import Path, PurePosixPath
import sys

from corpus import HERE, MANIFEST, NAMES, require
from run_closure import (decode_row, object_fields, read_rows,
                         require_pinned_version, validate_graph)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def expected_rows(raw):
    require(tuple(r["name"] for r in raw) == NAMES, "fixed corpus rows")
    result = []
    for row in raw:
        validate_graph(row)
        graph = row["result"]
        result.append({
            "name": row["name"], "lean_axioms": row["lean_axioms"],
            "status": graph["status"],
            "nodes": graph.get("graph", {}).get("nodes"),
            "edges": graph.get("graph", {}).get("edges"),
            "axioms_agree": graph.get("axioms_agree"),
            "missing": graph.get("missing"),
            "conversion": "NOT_RUN",
        })
    return result


def validate_summary_rows(summary, raw, baseline):
    expected = expected_rows(raw)
    require(type(summary) is list and len(summary) == len(expected), "summary rows")
    for got, want in zip(summary, expected):
        object_fields(got, want, "summary row")
        for key in ("nodes", "edges", "axioms_agree"):
            require(type(got[key]) is type(want[key]), "summary row type")
        require(got == want, "summary/raw mismatch")
    require(tuple(r["name"] for r in baseline) == NAMES, "baseline names")
    return sum(set(r["lean_axioms"]) == set(b["original_axioms"])
               for r, b in zip(expected, baseline))


def validate_inventory(inventory, expected_roots):
    object_fields(inventory, ("schema", "files", "bytes", "roots"), "inventory")
    require(inventory["schema"] == "lojban-proof.cache-inventory.v1", "cache schema")
    roots = inventory["roots"]
    require(type(roots) is list and len(roots) == expected_roots, "cache roots")
    count = total = 0
    for index, root in enumerate(roots):
        object_fields(root, ("index", "present", "files"), "cache root")
        require(type(root["index"]) is int and root["index"] == index, "cache index")
        require(type(root["present"]) is bool and type(root["files"]) is list, "cache root flags")
        require(root["present"] or not root["files"], "absent cache root has files")
        previous = ""
        for file in root["files"]:
            object_fields(file, ("path", "bytes", "sha256"), "cache file")
            path = file["path"]
            require(type(path) is str and bool(path) and "\x00" not in path, "cache path")
            relative = PurePosixPath(path)
            require(not relative.is_absolute() and ".." not in relative.parts and
                    relative.as_posix() == path and path > previous and
                    path.endswith((".olean", ".olean.private", ".olean.server", ".ilean", ".ir")),
                    "cache relative path/order")
            require(type(file["bytes"]) is int and file["bytes"] >= 0, "cache file bytes")
            require(type(file["sha256"]) is str and
                    re.fullmatch("[0-9a-f]{64}", file["sha256"]) is not None, "cache SHA-256")
            previous = path
            count += 1
            total += file["bytes"]
    require(type(inventory["files"]) is int and 1 <= count <= 50000 and
            inventory["files"] == count, "cache file count")
    require(type(inventory["bytes"]) is int and 0 <= total <= 16 * 1024**3 and
            inventory["bytes"] == total, "cache byte count")
    return count, total


def verify(out):
    summary = decode_row((out / "summary.json").read_text(encoding="utf-8"))
    require(summary["schema"] == "lojban-proof.mathlib-visible-closure.v1", "schema")
    require_pinned_version(summary["lean_version"])
    baseline = json.loads((HERE / "results-baseline.json").read_text(encoding="utf-8"))
    require(summary["packages"] == baseline["run"]["packages"], "pinned package list")
    for key, file in (
        ("manifest_sha256", MANIFEST),
        ("audit_sha256", HERE / "ClosureAudit.lean"),
        ("extract_sha256", HERE / "ExtractClosure.lean"),
        ("runner_sha256", HERE / "run_closure.py"),
        ("raw_sha256", out / "extract.log"),
        ("cache_inventory_sha256", out / "cache-inventory.json"),
    ):
        require(summary[key] == digest(file), f"{key} mismatch")
    for stage in ("compile", "extract"):
        require((out / f"{stage}.exit").read_text(encoding="utf-8") == "0\n",
                f"{stage} did not succeed")
    inventory = decode_row((out / "cache-inventory.json").read_text(encoding="utf-8"))
    count, total = validate_inventory(inventory, 1 + len(summary["packages"]))
    require(type(summary["cache_files"]) is int and summary["cache_files"] == count,
            "summary cache file count")
    require(type(summary["cache_bytes"]) is int and summary["cache_bytes"] == total,
            "summary cache byte count")
    raw = read_rows(out / "extract.log")
    matches = validate_summary_rows(summary["rows"], raw, baseline["results"])
    return {
        "fixed_declarations": len(raw),
        "baseline_lean_axioms_agree": matches,
        "visible_graphs": sum(r["status"] == "VISIBLE_GRAPH" for r in summary["rows"]),
        "visible_axiom_agreements": sum(r["axioms_agree"] is True for r in summary["rows"]),
        "conversion": "NOT_RUN",
    }


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_closure_run.py OUTPUT_DIRECTORY")
    print(json.dumps(verify(Path(sys.argv[1])), indent=2))
