import copy
import json
import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import addconstmap_semiconj_ir as ir


def find_decl(design, name):
    for decl in design["declarations"]:
        if decl["name"] == name:
            return decl
    raise AssertionError(f"missing declaration {name}")


class AddConstMapSemiconjDesignTest(unittest.TestCase):
    def setUp(self):
        self.design = ir.load_design()
        self.summary = ir.validate_design(self.design)

    def test_valid_design_and_status(self):
        self.assertEqual(self.summary["design_status"], "DESIGN_ONLY_NOT_CONVERSION")
        self.assertEqual(self.summary["lojban_conversion"], "NOT_RUN")
        self.assertFalse(self.summary["conversion_claim"])
        self.assertEqual(self.summary["fixed_theorem_denominator"], 17)
        self.assertEqual(self.summary["universe_parameters"], ["uF", "uG", "uH"])
        self.assertIn("AddConstMapClass.map_add_const", self.summary["projections"])
        self.assertIn("AddConstMap.map_add_const'", self.summary["projections"])

    def test_required_declarations_and_metadata(self):
        decls = {d["name"]: d for d in self.design["declarations"]}
        self.assertEqual(decls["AddConstMap"]["kind"], "structure")
        self.assertEqual(decls["AddConstMap"]["constructor"], "AddConstMap.mk")
        self.assertEqual(decls["AddConstMapClass"]["kind"], "class")
        self.assertEqual(
            decls["AddConstMapClass"]["outparam_parameters"], ["G", "H", "a", "b"]
        )
        self.assertEqual(decls["HAdd"]["outparam_parameters"], ["gamma"])
        self.assertEqual(decls["DFunLike"]["outparam_parameters"], ["alpha", "beta"])
        self.assertEqual(decls["instHAdd"]["source_class"], "Add")
        self.assertEqual(decls["instHAdd"]["target_class"], "HAdd")
        self.assertEqual(decls["Function.Semiconj"]["unfolding"], "delta_on_explicit_profile_request")

    def test_rejects_conversion_or_reproof_claims(self):
        for key, value in (
            ("design_status", "CONVERTED"),
            ("lojban_conversion", "LEAN_VERIFIED"),
            ("fixed_theorem_denominator", 12),
        ):
            bad = copy.deepcopy(self.design)
            bad[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["profile"]["forbidden_automation"]["typeclass_search"] = "ALLOWED"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["profile"]["surface_status"] = "LOWERED"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_universe_and_level_errors(self):
        bad = copy.deepcopy(self.design)
        find_decl(bad, "AddConstMap")["level_params"] = ["uG"]
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        find_decl(bad, "Add")["result_sort"] = "succ(uX)"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["equality"]["level_argument"] = "uH"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        herr = find_decl(bad, "HAdd")
        herr["outparam_parameters"] = []
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_missing_projection_or_structure_field(self):
        bad = copy.deepcopy(self.design)
        find_decl(bad, "AddConstMap")["fields"] = [
            f for f in find_decl(bad, "AddConstMap")["fields"] if f["name"] != "map_add_const'"
        ]
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        find_decl(bad, "Add")["fields"][0]["projection"] = "Add.addTypo"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        find_decl(bad, "Add")["fields"][0]["projection"] = "Add.add"
        find_decl(bad, "DFunLike")["fields"].append(
            {"name": "coe2", "projection": "DFunLike.coe2", "type_descriptor": "F -> F"}
        )
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_binder_order_and_projection_spine_errors(self):
        bad = copy.deepcopy(self.design)
        binders = bad["target_declaration"]["binders"]
        binders[3], binders[4] = binders[4], binders[3]
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["binders"][3]["binder"] = "explicit"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["proof"]["body"]["arguments"] = [
            "F",
            "G",
            "H",
            "a",
            "b",
            "instAddG",
            "instAddH",
            "instFunLike",
            "instAddConstMap",
            "f",
        ]
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["proof"]["uses_target_theorem"] = True
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_missing_unfolding_and_explicit_projection_use(self):
        bad = copy.deepcopy(self.design)
        bad["profile"]["unfolding"] = []
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["unfold"] = []
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["statement"]["args"][0] = "f"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_contradictory_fixed_metadata(self):
        for name, field, value in (
            ("AddConstMapClass", "result_sort", "1"),
            ("AddConstMap", "constructor", "NotAConstructor"),
            ("AddConstMap", "result_sort", "0"),
            ("Add", "result_sort", "0"),
            ("HAdd", "result_sort", "succ(u)"),
            ("DFunLike", "result_sort", "0"),
            ("instHAdd", "source_class", "HAdd"),
            ("instHAdd", "target_class", "Add"),
            ("instHAdd", "field_links", ["arbitrary dictionary"]),
            ("Function.Semiconj", "unfolding", "never"),
            ("FunLike", "unfolding", "never"),
        ):
            bad = copy.deepcopy(self.design)
            find_decl(bad, name)[field] = value
            with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                ir.validate_design(bad)

    def test_rejects_reordered_or_modified_statement_spine(self):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            bad = copy.deepcopy(self.design)
            args = bad["target_declaration"]["statement"]["args"]
            args[i], args[j] = args[j], args[i]
            with self.subTest(i=i, j=j), self.assertRaises(ValueError):
                ir.validate_design(bad)
        bad = copy.deepcopy(self.design)
        bad["target_declaration"]["statement"]["args"][1] += " b"
        with self.assertRaises(ValueError):
            ir.validate_design(bad)

    def test_rejects_duplicate_keys_in_artifact(self):
        raw = ir.DESIGN_PATH.read_text(encoding="utf-8")
        duplicate = raw.replace(
            '"schema": "lojban-proof.addconstmap-semiconj-design.v0",',
            '"schema": "lojban-proof.addconstmap-semiconj-design.v0",\n  "schema": "lojban-proof.addconstmap-semiconj-design.v0",',
            1,
        )
        with self.assertRaises(ValueError):
            json.loads(
                duplicate,
                object_pairs_hook=ir._no_duplicate_keys,
                parse_constant=ir._reject_constant,
            )

    def test_cli_outputs_design_only_summary(self):
        result = subprocess.run(
            [sys.executable, "-B", str(Path(ir.__file__))],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        summary = json.loads(result.stdout)
        self.assertEqual(summary["design_status"], "DESIGN_ONLY_NOT_CONVERSION")
        self.assertEqual(summary["lojban_conversion"], "NOT_RUN")
        self.assertFalse(summary["conversion_claim"])


if __name__ == "__main__":
    unittest.main()
