import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from run_poly_ir_negative import (EXPECTED_MUTATIONS, EXPECTED_TARGETS,
                                  MUTATION_SEQUENCE, expected_sequence, parse_log,
                                  validate_rows)


def fixture():
    return [{"target": target, "mutation": mutation,
             "status": "LEAN_KERNEL_ACCEPTED" if mutation == "identity_control"
                       else "LEAN_KERNEL_REJECTED",
             "category": "POSITIVE_CONTROL" if mutation == "identity_control"
                         else "WELL_TYPED_NONCONVERTIBLE",
             "reason": "none" if mutation == "identity_control" else "declTypeMismatch",
             "lojban_conversion": "NOT_RUN"}
            for target, mutation in expected_sequence()]


class PolyIRNegativeTests(unittest.TestCase):
    def test_published_run_matches_raw_evidence(self):
        here = Path(__file__).resolve().parent
        raw = here / "results-poly-ir-negative-20261218.log"
        summary = json.loads((here / "results-poly-ir-negative-20261218.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["schema"], "lojban-proof.reference-poly-ir-negative.v2")
        self.assertEqual(summary["raw_sha256"], hashlib.sha256(raw.read_bytes()).hexdigest())
        rows = parse_log(raw)
        self.assertEqual(rows, summary["rows"])
        counts = validate_rows(rows)
        for key, value in counts.items():
            self.assertEqual(summary[key], value)
        self.assertEqual(counts["categories"], {
            "ILL_TYPED": 15, "WELL_TYPED_NONCONVERTIBLE": 6, "WELL_TYPED_NON_PROP": 0})
        self.assertEqual(summary["source_sha256"], {
            "PolyIR.lean": "95a742699362e259db2325b42d033124c30b958d3504adba0567f7ec127e4d4f",
            "RecheckPolyIRNegative.lean": "50c8feb9689951c92dff51f970b47d7c099572f8f1897dd86a36482f5ba5347a",
            "run_poly_ir_negative.py": "b82f30821a867ccd4c5cf8167ceec976d705fc4c6bf9b56e49da67f933ba7818",
        })
        self.assertEqual(summary["fixed_theorem_denominator"], 17)
        self.assertEqual(summary["lojban_conversion"], "NOT_RUN")

    def test_merged_source_run_matches_current_sources(self):
        here = Path(__file__).resolve().parent
        raw = here / "results-poly-ir-negative-20261225.log"
        summary = json.loads((here / "results-poly-ir-negative-20261225.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["schema"], "lojban-proof.reference-poly-ir-negative.v2")
        self.assertEqual(summary["raw_sha256"], hashlib.sha256(raw.read_bytes()).hexdigest())
        rows = parse_log(raw)
        self.assertEqual(rows, summary["rows"])
        counts = validate_rows(rows)
        for key, value in counts.items():
            self.assertEqual(summary[key], value)
        self.assertEqual(counts["categories"], {
            "ILL_TYPED": 15, "WELL_TYPED_NONCONVERTIBLE": 6, "WELL_TYPED_NON_PROP": 0})
        # The rerun must describe the sources in this checkout, so a later
        # change to any of them makes this record visibly stale.
        self.assertEqual(summary["source_sha256"], {
            name: hashlib.sha256((here / name).read_bytes()).hexdigest()
            for name in ("PolyIR.lean", "RecheckPolyIRNegative.lean",
                         "run_poly_ir_negative.py")})
        self.assertEqual((summary["cache_files"], summary["cache_bytes"]),
                         (4480, 737533194))
        self.assertEqual(summary["fixed_theorem_denominator"], 17)
        self.assertEqual(summary["lojban_conversion"], "NOT_RUN")

    def test_fixed_target_and_mutation_counts(self):
        self.assertEqual(EXPECTED_TARGETS, 4)
        self.assertEqual(EXPECTED_MUTATIONS, 21)
        self.assertEqual([len(m) for _, m in MUTATION_SEQUENCE],
                         [5, 5, 5, 6])
        counts = validate_rows(fixture())
        self.assertEqual(counts, {"targets": 4, "controls": 4, "mutations": 21,
                                  "rejected": 21, "categories": {
                                      "ILL_TYPED": 0, "WELL_TYPED_NONCONVERTIBLE": 21,
                                      "WELL_TYPED_NON_PROP": 0}})

    def test_reject_changed_negative_claims(self):
        for mutate in (
            lambda r: r.pop(),
            lambda r: r.__setitem__(0, copy.deepcopy(r[1])),
            lambda r: r.reverse(),
            lambda r: r[0].update(target="Function.other"),
            lambda r: r[0].update(mutation="other"),
            lambda r: r[0].update(status="LEAN_KERNEL_REJECTED"),
            lambda r: r[1].update(status="LEAN_KERNEL_ACCEPTED"),
            lambda r: r[1].update(reason="deterministicTimeout"),
            lambda r: r[1].update(reason="excessiveMemory"),
            lambda r: r[1].update(reason="other"),
            lambda r: r[1].update(category="ILL_TYPED"),
            lambda r: r[0].update(lojban_conversion="VERIFIED"),
            lambda r: r[0].update(extra="unexpected"),
            lambda r: r[0].pop("status"),
        ):
            invalid = fixture()
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                validate_rows(invalid)

    def test_parse_requires_final_marker_and_known_lines(self):
        rows = fixture()
        lines = ["LP_POLY_IR_NEGATIVE " + json.dumps(row, separators=(",", ":"))
                 for row in rows]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "negative.log"
            path.write_text("\n".join(lines + ["LP_POLY_IR_NEGATIVE_OK 21"])
                            + "\n", encoding="utf-8")
            self.assertEqual(parse_log(path), rows)

            for bad in (
                lines,
                lines + ["LP_POLY_IR_NEGATIVE_OK 20"],
                lines + ["LP_POLY_IR_NEGATIVE_OK 21",
                         "LP_POLY_IR_NEGATIVE_OK 21"],
                lines + [""],
                lines + ["unexpected line"],
                lines + ["LP_POLY_IR_NEGATIVE_OK 21", "trailing"],
                ["LP_POLY_IR_NEGATIVE_OK 21"] + lines,
                ["LP_POLY_IR_NEGATIVE_OK 21"] + lines
                + ["LP_POLY_IR_NEGATIVE_OK 21"],
                lines[:10] + ["LP_POLY_IR_NEGATIVE_OK 21"] + lines[10:],
                lines[:10] + ["LP_POLY_IR_NEGATIVE_OK 21"] + lines[10:]
                + ["LP_POLY_IR_NEGATIVE_OK 21"],
            ):
                path.write_text("\n".join(bad) + "\n", encoding="utf-8")
                with self.subTest(lines=bad), self.assertRaises(ValueError):
                    parse_log(path)
            path.write_text("LP_POLY_IR_NEGATIVE_OK 21\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                parse_log(path)


if __name__ == "__main__":
    unittest.main()
