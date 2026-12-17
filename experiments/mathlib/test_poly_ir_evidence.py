import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from corpus import HERE, MANIFEST
from run_closure import cache_inventory
from run_poly_ir import TARGETS, V2_STATUSES, V2_ARITIES
from verify_poly_ir_run import SOURCE_FILES, STAGES, digest, verify


def rows_for(targets, statuses, arities):
    return [{"name": n, "status": status, "level_parameters": arity,
             "ir_json_bytes": 100, "visible_nodes": 5, "axioms": [],
             "lojban_conversion": "NOT_RUN"}
            for n, status, arity in zip(targets, statuses, arities)]


V2_ROWS = rows_for(TARGETS, V2_STATUSES, V2_ARITIES)


class PolyIREvidenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.out = self.root / "run"
        self.out.mkdir()
        cache = self.root / "cache"
        cache.mkdir()
        (cache / "A.olean").write_bytes(b"abc")
        roots = [str(cache)] + [
            str(self.root / f"absent-{index}") for index in range(8)
        ]
        self.inventory = cache_inventory(os.pathsep.join(roots))
        self.inventory_path = self.out / "cache-inventory.json"
        self.write_json(self.inventory_path, self.inventory)
        self.summary = self.make_summary("lojban-proof.reference-poly-ir.v2",
                                         V2_ROWS)
        self.write_summary()

    def tearDown(self):
        self.tmp.cleanup()

    def reset(self):
        self.tearDown()
        self.setUp()

    def write_json(self, path, value):
        path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

    def write_summary(self):
        self.write_json(self.out / "summary.json", self.summary)

    def write_log(self, rows):
        lines = [
            "LP_POLY_IR " + json.dumps(row, sort_keys=True) for row in rows
        ]
        path = self.out / "recheck.log"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return digest(path)

    def make_summary(self, schema, rows):
        raw_sha = self.write_log(rows)
        for stage in STAGES:
            (self.out / f"{stage}.exit").write_text("0\n", encoding="utf-8")
        baseline = json.loads(
            (HERE / "results-baseline.json").read_text(encoding="utf-8")
        )
        return {
            "schema": schema,
            "lean_version": (
                "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit "
                "eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)"
            ),
            "packages": baseline["run"]["packages"],
            "manifest_sha256": digest(MANIFEST),
            "source_sha256": {
                name: digest(HERE / name) for name in SOURCE_FILES
            },
            "raw_sha256": raw_sha,
            "cache_inventory_sha256": digest(self.inventory_path),
            "cache_files": self.inventory["files"],
            "cache_bytes": self.inventory["bytes"],
            "rows": copy.deepcopy(rows),
            "fixed_theorem_denominator": 17,
            "lojban_conversion": "NOT_RUN",
        }

    def assert_invalid(self):
        with self.assertRaises(ValueError):
            verify(self.out)

    def test_valid_v2_run(self):
        result = verify(self.out)
        self.assertEqual(result["reference_ir_rows"], 4)
        self.assertEqual(result["reference_ir_reproved"], 3)
        self.assertEqual(result["reference_ir_roundtrip"], 1)
        self.assertEqual(result["cache_files"], 1)
        self.assertEqual(result["cache_bytes"], 3)
        self.assertEqual(result["source_files_verified"], 4)
        self.assertEqual(result["lojban_conversion"], "NOT_RUN")

    def test_historical_v1_is_explicitly_unsupported(self):
        # Actual historical published summary, not synthetic current hashes.
        historical = json.loads(
            (HERE / "results-poly-ir-20261217.json").read_text(encoding="utf-8")
        )
        self.assertEqual(historical["schema"], "lojban-proof.reference-poly-ir.v1")
        self.assertNotEqual(historical["source_sha256"]["PolyIR.lean"],
                            digest(HERE / "PolyIR.lean"))
        self.summary = historical
        self.write_summary()
        with self.assertRaisesRegex(ValueError, "only current-source v2"):
            verify(self.out)
        # Even a forged v1 summary using current v2 hashes is unsupported.
        self.summary = self.make_summary("lojban-proof.reference-poly-ir.v1", V2_ROWS)
        self.write_summary()
        with self.assertRaisesRegex(ValueError, "only current-source v2"):
            verify(self.out)

    def test_summary_and_claim_mutations(self):
        for mutate in (
            lambda s: s.pop("schema"),
            lambda s: s.update(schema="unknown"),
            lambda s: s.update(lean_version="Lean (version 4.34.0)"),
            lambda s: s["packages"][0].update(revision="0" * 40),
            lambda s: s.update(fixed_theorem_denominator=12),
            lambda s: s.update(fixed_theorem_denominator=True),
            lambda s: s.update(lojban_conversion="VERIFIED"),
            lambda s: s.update(extra="unexpected"),
        ):
            with self.subTest(mutation=mutate):
                self.reset()
                mutate(self.summary)
                self.write_summary()
                self.assert_invalid()

    def test_source_manifest_and_log_hash_mutations(self):
        for name in SOURCE_FILES:
            with self.subTest(source=name):
                self.reset()
                self.summary["source_sha256"][name] = "0" * 64
                self.write_summary()
                self.assert_invalid()

        for mutate in (
            lambda s: s["source_sha256"].pop("PolyIR.lean"),
            lambda s: s.update(manifest_sha256="0" * 64),
            lambda s: s.update(raw_sha256="0" * 64),
            lambda s: s.update(cache_inventory_sha256="0" * 64),
        ):
            with self.subTest(mutation=mutate):
                self.reset()
                mutate(self.summary)
                self.write_summary()
                self.assert_invalid()

    def test_log_marker_and_row_mutation(self):
        for mutate in (
            lambda lines: lines.pop(),
            lambda lines: lines.reverse(),
            lambda lines: lines.__setitem__(0, "not a marker"),
            lambda lines: lines.append(lines[0]),
        ):
            with self.subTest(mutation=mutate):
                self.reset()
                lines = [
                    "LP_POLY_IR " + json.dumps(row, sort_keys=True)
                    for row in V2_ROWS
                ]
                mutate(lines)
                path = self.out / "recheck.log"
                path.write_text("\n".join(lines) + "\n", encoding="utf-8")
                self.summary["raw_sha256"] = digest(path)
                self.write_summary()
                self.assert_invalid()

        self.reset()
        rows = copy.deepcopy(V2_ROWS)
        rows[3]["status"] = "REFERENCE_IR_REPROVED"
        self.summary["raw_sha256"] = self.write_log(rows)
        self.write_summary()
        self.assert_invalid()

    def test_exit_code_mutations(self):
        for stage, content in (
            ("compile-ir", "1\n"),
            ("compile-audit", ""),
            ("recheck", "0"),
            ("recheck", " 0\n"),
        ):
            with self.subTest(stage=stage, content=content):
                self.reset()
                (self.out / f"{stage}.exit").write_text(content, encoding="utf-8")
                self.assert_invalid()

        self.reset()
        (self.out / "recheck.exit").write_bytes(b"0\r\n")
        self.assert_invalid()
        self.reset()
        (self.out / "compile-audit.exit").unlink()
        self.assert_invalid()

    def test_cache_inventory_mutations(self):
        for mutate in (
            lambda s: s.update(cache_files=True),
            lambda s: s.update(cache_files=2),
            lambda s: s.update(cache_bytes=3.0),
            lambda s: s.update(cache_bytes=4),
        ):
            with self.subTest(summary_mutation=mutate):
                self.reset()
                mutate(self.summary)
                self.write_summary()
                self.assert_invalid()

        for mutate in (
            lambda inv: inv.pop("schema"),
            lambda inv: inv.update(files=2),
            lambda inv: inv["roots"][0]["files"][0].update(sha256="x" * 64),
            lambda inv: inv["roots"].pop(),
        ):
            with self.subTest(inventory_mutation=mutate):
                self.reset()
                inventory = copy.deepcopy(self.inventory)
                mutate(inventory)
                self.write_json(self.inventory_path, inventory)
                self.summary["cache_inventory_sha256"] = digest(self.inventory_path)
                self.write_summary()
                self.assert_invalid()


if __name__ == "__main__":
    unittest.main()
