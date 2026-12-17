import copy
import hashlib
import json
import unittest

from corpus import HERE, MANIFEST
from run_closure import decode_row, require_pinned_version
from run_poly_ir import TARGETS, V1_TARGETS, V2_STATUSES, validate_rows, validate_rows_v2
from verify_evidence_revisions import (LEDGER, REPO_ROOT, SOURCE_FILES,
                                       validate_ledger, verify, verify_entry)


def fixture(targets, statuses, arities):
    return [{"name": n, "status": status, "level_parameters": arity,
             "ir_json_bytes": 100, "visible_nodes": 5, "axioms": [],
             "lojban_conversion": "NOT_RUN"}
            for n, status, arity in zip(targets, statuses, arities)]


def fixture_v1():
    return fixture(V1_TARGETS, ("REFERENCE_IR_REPROVED",) * 3, (2, 2, 3))


def fixture_v2():
    return fixture(TARGETS, V2_STATUSES, (2, 2, 3, 2))


class PolyIRTests(unittest.TestCase):
    def test_fixed_reference_subset(self):
        validate_rows(fixture_v1())

    def test_reject_changed_claims(self):
        for mutate in (
            lambda r: r.pop(),
            lambda r: r.reverse(),
            lambda r: r[0].update(level_parameters=1),
            lambda r: r[0].update(ir_json_bytes=True),
            lambda r: r[0].update(visible_nodes=4097),
            lambda r: r[0].update(axioms=["sorryAx"]),
            lambda r: r[0].update(lojban_conversion="VERIFIED"),
            lambda r: r[0].update(status="LEAN_VERIFIED"),
            lambda r: r[0].update(extra="unexpected"),
        ):
            invalid = copy.deepcopy(fixture_v1())
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_rows(invalid)

    def test_four_target_statuses(self):
        validate_rows_v2(fixture_v2())

    def test_reject_changed_four_target_claims(self):
        for mutate in (
            lambda r: r.pop(),
            lambda r: r.reverse(),
            lambda r: r[3].update(status="REFERENCE_IR_REPROVED"),
            lambda r: r[2].update(status="REFERENCE_IR_ROUNDTRIP"),
            lambda r: r[3].update(axioms=["sorryAx"]),
            lambda r: r[3].update(visible_nodes=None),
            lambda r: r[0].update(visible_nodes=True),
            lambda r: r[0].update(visible_nodes=4097),
            lambda r: r[3].update(visible_nodes=0),
            lambda r: r[0].update(level_parameters=1),
            lambda r: r[3].update(ir_json_bytes=0),
            lambda r: r[3].update(lojban_conversion="STATEMENT_ROUNDTRIP"),
            lambda r: r[3].update(extra="unexpected"),
        ):
            invalid = copy.deepcopy(fixture_v2())
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_rows_v2(invalid)

    def test_recorded_four_target_run(self):
        record = decode_row((HERE / "results-poly-ir-20261217-v2.json").read_text(encoding="utf-8"))
        raw = HERE / "results-poly-ir-20261217-v2.log"
        baseline = json.loads((HERE / "results-baseline.json").read_text(encoding="utf-8"))
        closure = json.loads((HERE / "results-closure-20261217.json").read_text(encoding="utf-8"))
        self.assertEqual(record["schema"], "lojban-proof.reference-poly-ir.v2")
        require_pinned_version(record["lean_version"])
        self.assertEqual(record["packages"], baseline["run"]["packages"])
        self.assertEqual(record["manifest_sha256"], hashlib.sha256(MANIFEST.read_bytes()).hexdigest())
        self.assertEqual(record["fixed_theorem_denominator"], 17)
        self.assertEqual(record["lojban_conversion"], "NOT_RUN")
        self.assertEqual(record["cache_inventory_sha256"], closure["cache_inventory_sha256"])
        self.assertEqual((record["cache_files"], record["cache_bytes"]), (4575, 748181161))
        self.assertEqual(record["raw_sha256"], hashlib.sha256(raw.read_bytes()).hexdigest())
        lines = raw.read_text(encoding="utf-8").splitlines()
        self.assertTrue(all(line.startswith("LP_POLY_IR ") for line in lines))
        rows = [decode_row(line.removeprefix("LP_POLY_IR ")) for line in lines]
        self.assertEqual(rows, record["rows"])
        validate_rows_v2(rows)
        self.assertEqual([r["ir_json_bytes"] for r in rows], [983, 788, 1465, 797])
        self.assertEqual([r["status"] for r in rows], list(V2_STATUSES))
        self.assertEqual(rows[3]["visible_nodes"], 7)
        self.assertEqual(rows[3]["axioms"], [])
        self.assertEqual(set(record["source_sha256"]), set(SOURCE_FILES))
        ledger = decode_row(LEDGER.read_text(encoding="utf-8"))
        validate_ledger(ledger)
        entry = next(e for e in ledger["entries"]
                     if e["evidence"] == "results-poly-ir-20261217-v2.json")
        self.assertEqual(entry["revision"], "73a810708a243c255a75185b0b2bbd80256cbce2")
        self.assertEqual(entry["tree"], "f1c41cf4a7aeed91766a337a850e9da2d48156c9")
        self.assertEqual(entry["source_directory"], "experiments/mathlib")
        self.assertEqual(record["source_sha256"],
                         {n: entry["sources"][n]["sha256"] for n in SOURCE_FILES})
        self.assertEqual(verify()["verified"], [{
            "evidence": "results-poly-ir-20261217-v2.json",
            "revision": entry["revision"], "sources": len(SOURCE_FILES)}])

    def test_ledger_validation_rejects_bad_records(self):
        for mutate in (
            lambda r: r.pop("schema"),
            lambda r: r.update(schema="other"),
            lambda r: r.update(entries={}),
            lambda r: r["entries"].append(copy.deepcopy(r["entries"][0])),
            lambda r: r["entries"][0].pop("tree"),
            lambda r: r["entries"][0].update(revision="0" * 39),
            lambda r: r["entries"][0].update(revision="A" * 40),
            lambda r: r["entries"][0].update(tree=True),
            lambda r: r["entries"][0].update(evidence="../results.json"),
            lambda r: r["entries"][0].update(evidence="missing.json"),
            lambda r: r["entries"][0].update(source_directory="../mathlib"),
            lambda r: r["entries"][0].update(source_directory="/tmp"),
            lambda r: r["entries"][0]["sources"].pop("PolyIR.lean"),
            lambda r: r["entries"][0]["sources"].update(Extra={"sha256": "0" * 64, "git_blob": "0" * 40}),
            lambda r: r["entries"][0]["sources"]["PolyIR.lean"].update(sha256="0" * 63),
            lambda r: r["entries"][0]["sources"]["PolyIR.lean"].update(git_blob="g" * 40),
            lambda r: r["entries"][0]["sources"]["PolyIR.lean"].update(extra="x"),
        ):
            invalid = decode_row(LEDGER.read_text(encoding="utf-8"))
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_ledger(invalid)

    def test_ledger_rejects_revision_mismatch(self):
        ledger = decode_row(LEDGER.read_text(encoding="utf-8"))
        for mutate in (
            lambda e: e.update(tree="0" * 40),
            lambda e: e.update(revision="0" * 40),
            lambda e: e["sources"]["PolyIR.lean"].update(sha256="0" * 64),
            lambda e: e["sources"]["PolyIR.lean"].update(git_blob="0" * 40),
        ):
            entry = copy.deepcopy(ledger["entries"][0])
            mutate(entry)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                verify_entry(entry, REPO_ROOT)

    def test_recorded_reference_run(self):
        record = decode_row((HERE / "results-poly-ir-20261217.json").read_text(encoding="utf-8"))
        raw = HERE / "results-poly-ir-20261217.log"
        baseline = json.loads((HERE / "results-baseline.json").read_text(encoding="utf-8"))
        closure = json.loads((HERE / "results-closure-20261217.json").read_text(encoding="utf-8"))
        self.assertEqual(record["schema"], "lojban-proof.reference-poly-ir.v1")
        require_pinned_version(record["lean_version"])
        self.assertEqual(record["packages"], baseline["run"]["packages"])
        self.assertEqual(record["manifest_sha256"], hashlib.sha256(MANIFEST.read_bytes()).hexdigest())
        self.assertEqual(record["fixed_theorem_denominator"], 17)
        self.assertEqual(record["lojban_conversion"], "NOT_RUN")
        self.assertEqual(record["cache_inventory_sha256"], closure["cache_inventory_sha256"])
        self.assertEqual((record["cache_files"], record["cache_bytes"]), (4575, 748181161))
        self.assertEqual(record["raw_sha256"], hashlib.sha256(raw.read_bytes()).hexdigest())
        lines = raw.read_text(encoding="utf-8").splitlines()
        self.assertTrue(all(line.startswith("LP_POLY_IR ") for line in lines))
        rows = [decode_row(line.removeprefix("LP_POLY_IR ")) for line in lines]
        self.assertEqual(rows, record["rows"])
        validate_rows(rows)
        self.assertEqual([r["ir_json_bytes"] for r in rows], [983, 788, 1465])
        self.assertEqual(set(record["source_sha256"]),
                         {"PolyIR.lean", "RecheckPolyIR.lean", "ClosureAudit.lean", "run_poly_ir.py"})
        for digest in record["source_sha256"].values():
            self.assertRegex(digest, r"^[0-9a-f]{64}$")
