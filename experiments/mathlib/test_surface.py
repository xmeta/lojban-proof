import unittest

from run_surface import FIXTURES, NAMES, decode_row, parse, rows, sentence, sha


class SurfaceTests(unittest.TestCase):
    def test_saved_documents(self):
        summary = decode_row((FIXTURES / "summary.json").read_text(encoding="utf8"))
        self.assertEqual(len(summary["results"]), 17)
        self.assertEqual({r["name"] for r in summary["results"]
                          if r["surface"] == "EXPERIMENTAL_KERNEL_CHECKED"}, set(NAMES))
        self.assertEqual(set(summary["files"]), {"export.log", "check.log", "peg.log"} |
                         {n + suffix for n in NAMES for suffix in (".lojban", ".json")})
        for name, digest in summary["files"].items():
            self.assertEqual(sha(FIXTURES / name), digest)
        reports = []
        for row in rows(FIXTURES / "export.log", "EXPORT "):
            name = row["name"]
            source = (FIXTURES / (name + ".lojban")).read_text(encoding="ascii")
            self.assertEqual(sentence(row["term"]), source)
            self.assertEqual(parse(source), row["term"])
            self.assertEqual(decode_row((FIXTURES / (name + ".json")).read_text()), row["term"])
            for s in source.splitlines():
                reports.append(f"SOURCE\t{s}\t{len(s)}/{len(s)}\tlimit=false\ttruncated=false")
        self.assertEqual((FIXTURES / "peg.log").read_text().splitlines(), reports)
        for row in rows(FIXTURES / "check.log", "CHECK "):
            self.assertTrue(row["proof"])
            self.assertEqual(len(row["graphs"]), 2)
            for graph in row["graphs"]:
                self.assertEqual(graph["visible_axioms"], [])
                self.assertTrue(graph["rows"])
                self.assertFalse(set(NAMES) & {node["name"] for node in graph["rows"]})

    def test_semiconjugacy_dictionaries_and_projection(self):
        name = "AddConstMapClass.semiconj"
        source = (FIXTURES / (name + ".lojban")).read_text()
        term = parse(source)
        modes = []
        while "pi" in term:
            modes.append(term["pi"]["binding"])
            term = term["pi"]["body"]
        self.assertEqual(modes, ["implicit"] * 3 + ["instanceImplicit"] +
                         ["implicit"] * 2 + ["instanceImplicit"] * 3 + ["explicit"])
        self.assertNotEqual(parse(source), parse(source.replace("mupli", "jarco", 1)))
        row = next(r for r in rows(FIXTURES / "check.log", "CHECK ") if r["name"] == name)
        for graph in row["graphs"]:
            nodes = {node["name"] for node in graph["rows"]}
            self.assertTrue({"AddConstMapClass.map_add_const", "DFunLike.coe",
                             "Function.Semiconj", "instHAdd", "HAdd.hAdd"} <= nodes)

    def test_invalid_documents(self):
        source = (FIXTURES / "Nat.succ_injective.lojban").read_text()
        for bad in (source + "\n", source.replace("frica", "basti"),
                    source.replace("frica", "jarco"), source.replace("frica", "unknown"),
                    source.replace("li pa boi", "li no pa boi", 1),
                    source.replace("jmina li pa", "jmina li re"),
                    source.replace("jmina li pa", "jmina li no"),
                    source.replace("li re boi li vo", "li vo boi li re"),
                    source.split("\n", 1)[1], source.rsplit("\n", 1)[0],
                    source + "\nli pa so boi cu balvi", "x" * 65537):
            with self.assertRaises(ValueError):
                parse(bad)

    def test_semantic_edits_survive_parsing(self):
        # A different valid tree must reach the statement comparison unchanged.
        for name, before, after in (("Nat.succ_injective", "balvi", "kancu"),
                                    ("Function.eval_apply", "mipri", "jarco"),
                                    ("Function.eval_apply", "namcu li no", "namcu li pa")):
            source = (FIXTURES / (name + ".lojban")).read_text()
            self.assertNotEqual(parse(source), parse(source.replace(before, after, 1)))

    def test_no_opaque_payload(self):
        for node in ({"raw": "sorry"}, {"bound": {"index": True}},
                     {"global": {"ref": "nat", "levels": [], "proof": "rfl"}}):
            with self.assertRaises(ValueError):
                sentence(node)
