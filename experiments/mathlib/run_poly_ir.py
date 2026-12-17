"""Bounded, pinned reference-side polymorphic equality IR experiment.

Does not generate Lojban, update dependencies or claim Rust verification.
"""
import hashlib
import json
import os
from pathlib import Path
import sys
import subprocess

from corpus import HERE, MANIFEST, require
from run_extract import check_environment
from run_closure import run_stage, require_pinned_version, cache_inventory, decode_row, object_fields

TARGETS = ("Function.eval_apply", "Function.const_def", "Function.onFun_apply",
           "Function.const_injective")
V1_TARGETS = TARGETS[:3]
V2_STATUSES = ("REFERENCE_IR_REPROVED", "REFERENCE_IR_REPROVED",
               "REFERENCE_IR_REPROVED", "REFERENCE_IR_ROUNDTRIP")
V2_ARITIES = (2, 2, 3, 2)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_rows(rows):
    """Strict validator for the saved v1 experiment (three reproved targets)."""
    require(type(rows) is list and len(rows) == len(V1_TARGETS), "target count")
    for row, target in zip(rows, V1_TARGETS):
        object_fields(row, ("name", "status", "level_parameters", "ir_json_bytes",
                            "visible_nodes", "axioms", "lojban_conversion"), "IR row")
        require(row["name"] == target, "target order")
        require(row["status"] == "REFERENCE_IR_REPROVED", "status")
        require(row["lojban_conversion"] == "NOT_RUN", "conversion status")
        require(type(row["axioms"]) is list and not row["axioms"], "axioms")
        for field, maximum in (("level_parameters", 16), ("ir_json_bytes", 2**20),
                               ("visible_nodes", 4096)):
            require(type(row[field]) is int and 1 <= row[field] <= maximum, field)
    require([r["level_parameters"] for r in rows] == list(V2_ARITIES[:3]), "universe arity")


def validate_rows_v2(rows):
    """Strict validator for the four-target experiment.

    Rows with constructed proofs require an audited visible graph and an
    empty axiom list. A roundtrip-only row reports null for both fields.
    """
    require(type(rows) is list and len(rows) == len(TARGETS), "target count")
    for row, target, status in zip(rows, TARGETS, V2_STATUSES):
        object_fields(row, ("name", "status", "level_parameters", "ir_json_bytes",
                            "visible_nodes", "axioms", "lojban_conversion"), "IR row")
        require(row["name"] == target, "target order")
        require(row["status"] == status, "status")
        require(row["lojban_conversion"] == "NOT_RUN", "conversion status")
        for field, maximum in (("level_parameters", 16), ("ir_json_bytes", 2**20)):
            require(type(row[field]) is int and 1 <= row[field] <= maximum, field)
        if status == "REFERENCE_IR_REPROVED":
            require(type(row["visible_nodes"]) is int and 1 <= row["visible_nodes"] <= 4096,
                    "visible_nodes")
            require(type(row["axioms"]) is list and not row["axioms"], "axioms")
        else:
            require(row["visible_nodes"] is None and row["axioms"] is None,
                    "roundtrip-only audit fields")
    require([r["level_parameters"] for r in rows] == list(V2_ARITIES), "universe arity")


def compile_ir(lean, env, out):
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "PolyIR.olean"),
               str(HERE / "PolyIR.lean")], HERE, env, out, "compile-ir", 240)


def smoke(out):
    env = {**os.environ, "ELAN_TOOLCHAIN": "leanprover/lean4:v4.35.0"}
    lean = subprocess.check_output(["elan", "which", "lean"], env=env, timeout=15).decode().strip()
    require_pinned_version(subprocess.check_output([lean, "--version"], timeout=15).decode().strip())
    out.mkdir(parents=True, exist_ok=False)
    env["LEAN_PATH"] = str(out)
    compile_ir(lean, env, out)
    run_stage([lean, str(HERE / "PolyIRSmoke.lean")], HERE, env, out, "smoke-ir", 240)
    require("LP_POLY_IR_SMOKE_OK" in (out / "smoke-ir.log").read_text().splitlines(),
            "smoke marker missing")
    print("LP_POLY_IR_SMOKE_OK")


def run(root, out):
    _, packages, lean, version, lean_path = check_environment(root)
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(out), lean_path))}
    inventory = cache_inventory(lean_path)
    path = out / "cache-inventory.json"
    path.write_text(json.dumps(inventory, indent=2) + "\n", encoding="utf-8")
    compile_ir(lean, env, out)
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "ClosureAudit.olean"),
               str(HERE / "ClosureAudit.lean")], HERE, env, out, "compile-audit", 240)
    run_stage([lean, str(HERE / "RecheckPolyIR.lean")], root, env, out, "recheck", 240)
    require(cache_inventory(lean_path) == inventory, "cache changed")
    raw = out / "recheck.log"
    rows = [decode_row(line.removeprefix("LP_POLY_IR "))
            for line in raw.read_text(encoding="utf-8").splitlines()
            if line.startswith("LP_POLY_IR ")]
    validate_rows_v2(rows)
    summary = {
        "schema": "lojban-proof.reference-poly-ir.v2",
        "lean_version": version,
        "packages": packages,
        "manifest_sha256": sha(MANIFEST),
        "source_sha256": {n: sha(HERE / n) for n in
                          ("PolyIR.lean", "RecheckPolyIR.lean", "ClosureAudit.lean", "run_poly_ir.py")},
        "raw_sha256": sha(raw),
        "cache_inventory_sha256": sha(path),
        "cache_files": inventory["files"],
        "cache_bytes": inventory["bytes"],
        "rows": rows,
        "fixed_theorem_denominator": 17,
        "lojban_conversion": "NOT_RUN",
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("reference IR roundtrip:", len(rows), "of 17 fixed theorems; constructed reproofs:",
          sum(r["status"] == "REFERENCE_IR_REPROVED" for r in rows), "; Lojban NOT_RUN")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: run_poly_ir.py MATHLIB_CHECKOUT|--smoke NEW_OUTPUT_DIRECTORY")
    if sys.argv[1] == "--smoke":
        smoke(Path(sys.argv[2]).resolve())
    else:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
