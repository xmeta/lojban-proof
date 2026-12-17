"""Run the PolyIR negative kernel-rejection tests on pinned Mathlib.

The Lean file submits identity conversion witnesses for mutated PolyIR types
to the Lean kernel and requires each one to be rejected. This runner validates
the four fixed targets and 21 fixed mutations; it does not convert Lojban text.
"""
import hashlib
import json
import os
from pathlib import Path
import sys

from corpus import HERE, MANIFEST, require
from run_closure import (cache_inventory, decode_row, object_fields,
                         require_pinned_version, run_stage)
from run_extract import check_environment
from run_poly_ir import compile_ir

SOURCE_FILES = ("PolyIR.lean", "RecheckPolyIRNegative.lean",
                "run_poly_ir_negative.py")
MUTATION_SEQUENCE = (
    ("Function.eval_apply", (
        "binder_swap", "quantifier_scope_shrink", "argument_swap",
        "target_specialization", "universe_argument_change")),
    ("Function.const_def", (
        "binder_swap", "quantifier_scope_shrink", "argument_swap",
        "target_specialization", "universe_argument_change")),
    ("Function.onFun_apply", (
        "binder_swap", "quantifier_scope_shrink", "argument_swap",
        "target_specialization", "universe_argument_change")),
    ("Function.const_injective", (
        "binder_swap", "quantifier_scope_shrink",
        "typeclass_assumption_removal", "argument_swap",
        "target_specialization", "universe_argument_change")),
)
EXPECTED_TARGETS = 4
EXPECTED_MUTATIONS = 21
ROW_FIELDS = ("target", "mutation", "status", "lojban_conversion")


def expected_pairs():
    return [(target, mutation)
            for target, mutations in MUTATION_SEQUENCE
            for mutation in mutations]


def validate_rows(rows):
    require(type(rows) is list, "negative rows")
    require(len(rows) == EXPECTED_MUTATIONS, "negative mutation count")
    pairs = expected_pairs()
    require(len(pairs) == EXPECTED_MUTATIONS, "fixed mutation sequence")
    for row, (target, mutation) in zip(rows, pairs):
        object_fields(row, ROW_FIELDS, "negative row")
        require(row["target"] == target, "negative target order")
        require(row["mutation"] == mutation, "negative mutation order")
        require(row["status"] == "LEAN_KERNEL_REJECTED", "rejection status")
        require(row["lojban_conversion"] == "NOT_RUN", "conversion status")
    return {
        "targets": len({row["target"] for row in rows}),
        "mutations": len(rows),
        "rejected": sum(row["status"] == "LEAN_KERNEL_REJECTED"
                        for row in rows),
    }


def parse_log(path):
    rows = []
    markers = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("LP_POLY_IR_NEGATIVE "):
            rows.append(decode_row(line.removeprefix("LP_POLY_IR_NEGATIVE ")))
        elif line.startswith("LP_POLY_IR_NEGATIVE_OK"):
            markers.append(line)
        else:
            raise ValueError("unexpected negative log line")
    require(markers == [f"LP_POLY_IR_NEGATIVE_OK {EXPECTED_MUTATIONS}"],
            "negative completion marker")
    return rows


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(root, out):
    _, packages, lean, version, lean_path = check_environment(root)
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(out), lean_path))}
    inventory = cache_inventory(lean_path)
    inventory_path = out / "cache-inventory.json"
    inventory_path.write_text(json.dumps(inventory, indent=2) + "\n",
                              encoding="utf-8")
    compile_ir(lean, env, out)
    run_stage([lean, str(HERE / "RecheckPolyIRNegative.lean")], root, env,
              out, "negative", 240)
    require(cache_inventory(lean_path) == inventory, "cache changed")
    raw = out / "negative.log"
    rows = parse_log(raw)
    counts = validate_rows(rows)
    summary = {
        "schema": "lojban-proof.reference-poly-ir-negative.v1",
        "lean_version": version,
        "packages": packages,
        "manifest_sha256": sha(MANIFEST),
        "source_sha256": {name: sha(HERE / name) for name in SOURCE_FILES},
        "raw_sha256": sha(raw),
        "cache_inventory_sha256": sha(inventory_path),
        "cache_files": inventory["files"],
        "cache_bytes": inventory["bytes"],
        "rows": rows,
        "targets": counts["targets"],
        "mutations": counts["mutations"],
        "rejected": counts["rejected"],
        "fixed_theorem_denominator": 17,
        "lojban_conversion": "NOT_RUN",
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n",
                                      encoding="utf-8")
    print("reference IR negative kernel rejections:",
          f"{counts['rejected']} of {EXPECTED_MUTATIONS} mutations across",
          f"{EXPECTED_TARGETS} targets; Lojban NOT_RUN")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(
            "usage: run_poly_ir_negative.py MATHLIB_CHECKOUT NEW_OUTPUT_DIRECTORY"
        )
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
