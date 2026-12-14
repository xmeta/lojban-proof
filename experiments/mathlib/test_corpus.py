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
        self.assertEqual(results["manifest_sha256"],
                         hashlib.sha256(corpus.MANIFEST.read_bytes()).hexdigest())
        rows = results["results"]
        self.assertEqual(tuple(r["name"] for r in rows), corpus.NAMES)
        self.assertEqual(sum(r["elaborated_type"] == "EXTRACTED" for r in rows), 19)
        self.assertEqual(sum(r["reference_reproof"]["status"] == "LEAN_REPROVED_ORIGINAL_TYPE"
                             for r in rows), 3)
        for row in rows:
            self.assertEqual([row[k] for k in ("conversion", "meaning", "lean", "rust")],
                             ["NOT_RUN"] * 4)
            self.assertIsNone(row["lojban_bytes"])
            self.assertIsNone(row["proof_bytes"])
        self.assertEqual(results["run"]["exit_code"], 0)
        self.assertGreater(results["run"]["peak_rss_bytes"], 0)


if __name__ == "__main__":
    unittest.main()
