import copy
import hashlib
import json
import pathlib
import tempfile
import unittest
from unittest.mock import patch

import corpus


class CorpusTests(unittest.TestCase):
    def test_fixed_denominators(self):
        manifest = corpus.load()
        self.assertEqual(len(manifest["modules"]), 4)
        rows = [c for m in manifest["modules"] for c in m["candidates"]]
        self.assertEqual(len(rows), 19)
        self.assertEqual(sum(c["kind"] == "theorem" for c in rows), 17)

    def test_denominator_changes_fail_closed(self):
        original = corpus.load()
        for mutate in (
            lambda m: m["modules"][0]["candidates"].pop(),
            lambda m: m["modules"][1]["candidates"].reverse(),
            lambda m: m.update(success_target=11),
            lambda m: m.update(mathlib_revision="0" * 40),
        ):
            data = copy.deepcopy(original)
            mutate(data)
            with tempfile.TemporaryDirectory() as directory:
                p = pathlib.Path(directory) / "manifest.json"
                p.write_text(json.dumps(data), encoding="utf-8")
                with patch.object(corpus, "MANIFEST", p):
                    with self.assertRaises(ValueError):
                        corpus.load()

    def test_source_hash_mutation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            path = root / "lean-toolchain"
            expected = b"leanprover/lean4:v4.35.0\n"
            path.write_bytes(expected)
            digest = hashlib.sha256(expected).hexdigest()
            self.assertEqual(corpus.verify_file(root, "lean-toolchain", digest), expected)
            path.write_bytes(expected + b" ")
            with self.assertRaises(ValueError):
                corpus.verify_file(root, "lean-toolchain", digest)

    def test_recorded_results_do_not_claim_conversion(self):
        results = json.loads((corpus.HERE / "results-baseline.json").read_text(encoding="utf-8"))
        self.check_baseline(results)

    def check_baseline(self, results):
        manifest = corpus.load()
        self.assertEqual(results["schema"], "lojban-proof.mathlib-results.v1")
        self.assertEqual(results["theorem_denominator"], manifest["theorem_count"])
        self.assertEqual(results["declaration_denominator"], manifest["declaration_count"])
        self.assertEqual(results["manifest_sha256"],
                         hashlib.sha256(corpus.MANIFEST.read_bytes()).hexdigest())
        rows = results["results"]
        self.assertEqual(tuple(r["name"] for r in rows), corpus.NAMES)
        expected = [(m["module"], c) for m in manifest["modules"] for c in m["candidates"]]
        reproved = {"Function.eval_apply", "Function.const_def", "Function.onFun_apply"}
        for row, (module, candidate) in zip(rows, expected):
            self.assertEqual(row["module"], module)
            self.assertEqual(row["kind"], candidate["kind"])
            self.assertEqual(row["source_line"], candidate["line"])
            self.assertEqual(row["inferred_gaps"], candidate["gaps"])
            self.assertEqual(row["source_status"], "SOURCE_MATCHED")
            self.assertEqual(row["elaborated_type"], "EXTRACTED")
            self.assertRegex(row["type_repr_sha256"], r"^[0-9a-f]{64}$")
            proof = row["reference_reproof"]
            if row["name"] in reproved:
                self.assertEqual(proof["status"], "LEAN_REPROVED_ORIGINAL_TYPE")
                self.assertEqual(proof["axioms"], [])
                self.assertIn("Eq.refl", proof["proof_constants"])
                self.assertFalse(reproved.intersection(proof["proof_constants"]))
                self.assertGreater(proof["proof_repr_utf8_bytes"], 0)
            else:
                self.assertEqual(proof, {"status": "NOT_RUN"})
            self.assertEqual([row[k] for k in ("conversion", "meaning", "lean", "rust")],
                             ["NOT_RUN"] * 4)
            self.assertIsNone(row["lojban_bytes"])
            self.assertIsNone(row["proof_bytes"])
        self.assertEqual(results["run"]["exit_code"], 0)
        self.assertGreater(results["run"]["peak_rss_bytes"], 0)

    def test_baseline_mutations_fail_closed(self):
        original = json.loads((corpus.HERE / "results-baseline.json").read_text(encoding="utf-8"))
        for mutate in (
            lambda r: r.update(schema="unknown"),
            lambda r: r.update(theorem_denominator=3),
            lambda r: r.update(declaration_denominator=0),
            lambda r: r["results"][0].update(kind="theorem"),
            lambda r: r["results"][0].update(module="invalid.module"),
            lambda r: r["results"][0].update(source_line=1),
            lambda r: r["results"][8]["reference_reproof"].update(axioms=["sorryAx"]),
            lambda r: r["results"][8]["reference_reproof"]["proof_constants"].append("Function.eval_apply"),
            lambda r: r["results"][8].update(reference_reproof={"status": "NOT_RUN"}),
            lambda r: r["results"][0].update(conversion="SUCCESS"),
        ):
            with self.subTest(mutation=mutate):
                data = copy.deepcopy(original)
                mutate(data)
                with self.assertRaises(AssertionError):
                    self.check_baseline(data)


if __name__ == "__main__":
    unittest.main()
