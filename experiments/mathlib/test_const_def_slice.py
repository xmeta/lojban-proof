import copy
import hashlib
import json
import unittest

import run_const_def_slice as slice


class ConstDefSliceTests(unittest.TestCase):
    def test_canonical_surface_and_exact_ir(self):
        term, text = slice.canonical_term()
        self.assertEqual(slice.SOURCE_PATH.read_text(encoding="utf-8"),
                         slice.SOURCE + "\n")
        self.assertEqual(len(slice.SOURCE), 92)
        self.assertEqual(slice.lower_surface(slice.parse_surface(slice.SOURCE)), term)
        self.assertEqual(json.loads(text), term)
        # Exact PolyIR JSON generated from the Mathlib elaborated type at
        # development time (reference comparison only, not input to the slice).
        self.assertEqual(len(text.encode()), 788)
        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(),
                         "00a2d4342c64a302529cef8ccd6e78a92bf9d756fb93df2228570d42256df428")

    def test_rejects_unsupported_surface_forms(self):
        bad_sources = [
            slice.SOURCE + " ",
            slice.SOURCE.replace(" ", "  ", 1),
            slice.SOURCE + "\n",
            slice.SOURCE.replace("ro ko'a ", "", 1),
            slice.SOURCE.replace("ro bu'i zo'u ", "zo'u ", 1),
            slice.SOURCE.replace("zo'u", ""),
            slice.SOURCE.replace("du", "du mi", 1),
            slice.SOURCE.replace("ce'u", "", 1),
            slice.SOURCE.replace(" bu'i kei", " kei", 1),
            slice.SOURCE.replace(" kei", "", 1),
            slice.SOURCE.replace("bei ko'a", "", 1),
            slice.SOURCE.replace("lo fancu", "lo pilji", 1),
            slice.SOURCE.replace("ko'e", "de", 1),
            slice.SOURCE.replace("lo ka ce'u bu'i kei", "lo ka ce'u bu'i", 1),
        ]
        for source in bad_sources:
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    slice.parse_surface(source)

    def test_rejects_shape_and_whitelist_changes(self):
        surface = slice.parse_surface(slice.SOURCE)
        swapped = copy.deepcopy(surface)
        swapped["rhs"] = ("global", "fancu", (
            ("bound", "ko'a"), ("bound", "ko'e"), ("bound", "bu'i")))
        with self.assertRaises(ValueError):
            slice.lower_surface(swapped)
        reversed_eq = copy.deepcopy(surface)
        reversed_eq["lhs"], reversed_eq["rhs"] = reversed_eq["rhs"], reversed_eq["lhs"]
        with self.assertRaises(ValueError):
            slice.lower_surface(reversed_eq)
        bad_lambda = copy.deepcopy(surface)
        bad_lambda["lhs"] = ("lambda", "ko'e")
        with self.assertRaises(ValueError):
            slice.lower_surface(bad_lambda)
        with self.assertRaises(ValueError):
            slice.lower_surface({"lhs": surface["lhs"], "rhs": surface["rhs"]})

    def test_row_validation_keeps_experimental_status(self):
        row = {"name": "Function.const_def", "status": slice.STATUS,
               "lojban_conversion": "NOT_RUN", "profile": slice.PROFILE,
               "level_parameters": 2, "ir_json_bytes": 788,
               "ir_exact_match": True, "visible_nodes": 4, "axioms": []}
        slice.validate_row(row)
        for mutate in (
            lambda r: r.update(name="Function.eval_apply"),
            lambda r: r.update(status="LEJAN_VERIFIED"),
            lambda r: r.update(lojban_conversion="LEAN_VERIFIED"),
            lambda r: r.update(profile="eval-apply-minimal-v0"),
            lambda r: r.update(axioms=["sorryAx"]),
            lambda r: r.update(level_parameters=1),
            lambda r: r.update(ir_exact_match="yes"),
            lambda r: r.update(visible_nodes=0),
            lambda r: r.update(extra="x"),
        ):
            invalid = copy.deepcopy(row)
            mutate(invalid)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                slice.validate_row(invalid)


if __name__ == "__main__":
    unittest.main()
