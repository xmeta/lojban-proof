import copy
import hashlib
import json
import unittest

from corpus import HERE, MANIFEST
from run_closure import decode_row, require_pinned_version
from run_poly_ir import TARGETS, validate_rows


def fixture():
    return [{"name": n, "status": "REFERENCE_IR_REPROVED",
             "level_parameters": arity, "ir_json_bytes": 100,
             "visible_nodes": 5, "axioms": [], "lojban_conversion": "NOT_RUN"}
            for n, arity in zip(TARGETS, (2, 2, 3))]


class PolyIRTests(unittest.TestCase):
    def test_fixed_reference_subset(self):
        validate_rows(fixture())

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
            invalid = copy.deepcopy(fixture())
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_rows(invalid)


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
