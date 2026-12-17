"""Revalidate a saved local PolyIR run against raw records and fixed inputs.

This checks consistency of saved evidence with the current source files and
fixed inputs; it supports only v2 runs whose source hashes match this
checkout. Historical v1 evidence is preserved, not reinterpreted using
current sources. This is not authentication or independent Lean execution.
"""
import json
from pathlib import Path
import sys

from corpus import HERE, MANIFEST, require
from run_closure import decode_row, object_fields, require_pinned_version
from run_poly_ir import validate_rows_v2
from verify_closure_run import digest, validate_inventory

SOURCE_FILES = ("PolyIR.lean", "RecheckPolyIR.lean", "ClosureAudit.lean",
                "run_poly_ir.py")
SUMMARY_FIELDS = (
    "schema", "lean_version", "packages", "manifest_sha256",
    "source_sha256", "raw_sha256", "cache_inventory_sha256",
    "cache_files", "cache_bytes", "rows", "fixed_theorem_denominator",
    "lojban_conversion",
)
SCHEMAS = {
    "lojban-proof.reference-poly-ir.v2": validate_rows_v2,
}
STAGES = ("compile-ir", "compile-audit", "recheck")


def read_rows(raw):
    lines = raw.read_text(encoding="utf-8").splitlines()
    require(all(line.startswith("LP_POLY_IR ") for line in lines),
            "recheck log markers")
    return [decode_row(line.removeprefix("LP_POLY_IR ")) for line in lines]


def verify(out):
    summary = decode_row((out / "summary.json").read_text(encoding="utf-8"))
    object_fields(summary, SUMMARY_FIELDS, "summary")
    schema = summary["schema"]
    require(type(schema) is str and schema in SCHEMAS,
            "unsupported schema: only current-source v2 runs are supported")
    validate = SCHEMAS[schema]
    require_pinned_version(summary["lean_version"])

    baseline = json.loads(
        (HERE / "results-baseline.json").read_text(encoding="utf-8")
    )
    require(summary["packages"] == baseline["run"]["packages"],
            "pinned package list")
    require(summary["manifest_sha256"] == digest(MANIFEST),
            "manifest_sha256 mismatch")

    sources = summary["source_sha256"]
    object_fields(sources, SOURCE_FILES, "source hashes")
    for name in SOURCE_FILES:
        require(type(sources[name]) is str and
                sources[name] == digest(HERE / name),
                f"{name} source hash mismatch")

    raw_path = out / "recheck.log"
    require(summary["raw_sha256"] == digest(raw_path), "raw_sha256 mismatch")
    inventory_path = out / "cache-inventory.json"
    require(summary["cache_inventory_sha256"] == digest(inventory_path),
            "cache_inventory_sha256 mismatch")

    for stage in STAGES:
        try:
            code = (out / f"{stage}.exit").read_bytes()
        except OSError as error:
            raise ValueError(f"{stage} exit unreadable") from error
        require(code == b"0\n", f"{stage} did not succeed")

    inventory = decode_row(inventory_path.read_text(encoding="utf-8"))
    count, total = validate_inventory(
        inventory, 1 + len(summary["packages"])
    )
    require(type(summary["cache_files"]) is int and
            summary["cache_files"] == count, "summary cache file count")
    require(type(summary["cache_bytes"]) is int and
            summary["cache_bytes"] == total, "summary cache byte count")

    raw_rows = read_rows(raw_path)
    validate(raw_rows)
    validate(summary["rows"])
    require(raw_rows == summary["rows"], "summary/raw mismatch")

    require(type(summary["fixed_theorem_denominator"]) is int and
            summary["fixed_theorem_denominator"] == 17,
            "fixed theorem denominator")
    require(summary["lojban_conversion"] == "NOT_RUN",
            "conversion status")

    return {
        "schema": schema,
        "reference_ir_rows": len(raw_rows),
        "reference_ir_reproved": sum(
            row["status"] == "REFERENCE_IR_REPROVED" for row in raw_rows
        ),
        "reference_ir_roundtrip": sum(
            row["status"] == "REFERENCE_IR_ROUNDTRIP" for row in raw_rows
        ),
        "cache_files": count,
        "cache_bytes": total,
        "source_files_verified": len(SOURCE_FILES),
        "lojban_conversion": "NOT_RUN",
    }


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_poly_ir_run.py OUTPUT_DIRECTORY")
    print(json.dumps(verify(Path(sys.argv[1])), indent=2))
