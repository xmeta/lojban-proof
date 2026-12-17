import copy
import json
import hashlib
import unittest

from corpus import NAMES, HERE, MANIFEST
from verify_closure_run import expected_rows, validate_summary_rows, validate_inventory


def fixture():
    raw = [{"name": n, "lean_axioms": [], "result": {"status": "LIMIT"}} for n in NAMES]
    baseline = [{"name": n, "original_axioms": []} for n in NAMES]
    return expected_rows(raw), raw, baseline


class ClosureEvidenceTests(unittest.TestCase):
    def test_complete_denominator_and_incomplete_status(self):
        summary, raw, baseline = fixture()
        self.assertEqual(validate_summary_rows(summary, raw, baseline), 19)
        baseline[-1]["original_axioms"] = ["extra"]
        self.assertEqual(validate_summary_rows(summary, raw, baseline), 18)

    def test_saved_summary_mutations(self):
        for mutate in (
            lambda r: r.pop(),
            lambda r: r.reverse(),
            lambda r: r[0].update(conversion="VERIFIED"),
            lambda r: r[0].update(nodes=0),
            lambda r: r[0].update(axioms_agree=False),
            lambda r: r[0].update(status="VISIBLE_GRAPH"),
            lambda r: r[0].update(lean_axioms=["extra"]),
        ):
            summary, raw, baseline = fixture()
            mutate(summary)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_summary_rows(summary, raw, baseline)

    def test_mutated_raw_and_type_counts(self):
        summary, raw, baseline = fixture()
        graph = {"nodes": 1, "edges": 0, "visible_axioms": [], "rows": [{
            "name": NAMES[0], "type_refs": [], "value_refs": [], "constructor_refs": [],
            "has_value": False, "is_axiom": False,
        }]}
        raw[0]["result"] = {"status": "VISIBLE_GRAPH", "graph": graph, "axioms_agree": True}
        summary = expected_rows(raw)
        self.assertEqual(validate_summary_rows(summary, raw, baseline), 19)
        for key, value in (("nodes", True), ("edges", False), ("axioms_agree", 1)):
            invalid = copy.deepcopy(summary)
            invalid[0][key] = value
            with self.assertRaises(ValueError):
                validate_summary_rows(invalid, raw, baseline)
        raw.pop()
        with self.assertRaises(ValueError):
            validate_summary_rows(summary, raw, baseline)


    def test_inventory_evidence_mutations(self):
        inv = {"schema":"lojban-proof.cache-inventory.v1","files":1,"bytes":3,
               "roots":[{"index":0,"present":True,"files":[
                   {"path":"A/B.olean","bytes":3,"sha256":"a"*64}]},
                   {"index":1,"present":False,"files":[]}]}
        self.assertEqual(validate_inventory(inv,2),(1,3))
        for mutate in (
            lambda r: r.update(files=True),
            lambda r: r.update(bytes=3.0),
            lambda r: r["roots"][0].update(index=False),
            lambda r: r["roots"][0].update(present=False),
            lambda r: r["roots"][0]["files"][0].update(path="../B.olean"),
            lambda r: r["roots"][0]["files"][0].update(path="/B.olean"),
            lambda r: r["roots"][0]["files"][0].update(bytes=-1),
            lambda r: r["roots"][0]["files"][0].update(sha256="x"*64),
            lambda r: r["roots"][0]["files"].append(r["roots"][0]["files"][0]),
            lambda r: r["roots"].reverse(),
        ):
            invalid = copy.deepcopy(inv)
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_inventory(invalid,2)


    def test_recorded_mathlib_closure_summary(self):
        record = json.loads((HERE / "results-closure-20261217.json").read_text(encoding="utf-8"))
        baseline = json.loads((HERE / "results-baseline.json").read_text(encoding="utf-8"))
        self.assertEqual(record["schema"], "lojban-proof.mathlib-visible-closure.v1")
        self.assertEqual(record["manifest_sha256"], hashlib.sha256(MANIFEST.read_bytes()).hexdigest())
        self.assertEqual(record["packages"], baseline["run"]["packages"])
        self.assertEqual(tuple(r["name"] for r in record["rows"]), NAMES)
        self.assertEqual((record["cache_files"], record["cache_bytes"]), (4575, 748181161))
        for key in ("audit_sha256", "extract_sha256", "runner_sha256",
                    "raw_sha256", "cache_inventory_sha256"):
            self.assertRegex(record[key], r"^[0-9a-f]{64}$")
        for row, original in zip(record["rows"], baseline["results"]):
            self.assertEqual(row["status"], "VISIBLE_GRAPH")
            self.assertEqual(row["conversion"], "NOT_RUN")
            self.assertIs(row["axioms_agree"], True)
            self.assertIsNone(row["missing"])
            self.assertEqual(row["lean_axioms"], original["original_axioms"])
            self.assertIs(type(row["nodes"]), int)
            self.assertIs(type(row["edges"]), int)
            self.assertTrue(1 <= row["nodes"] <= 4096)
            self.assertTrue(0 <= row["edges"] <= 65536)
