import copy
import hashlib
import os
from pathlib import Path
import tempfile
import unittest

from run_closure import validate_graph, decode_row, cache_inventory


def fixture():
    def row(name, types, values, constructors=(), axiom=False):
        return {"name": name, "type_refs": types, "value_refs": values,
                "constructor_refs": list(constructors), "has_value": bool(values), "is_axiom": axiom}
    rows = [row("root", [], ["alias"]), row("alias", ["T"], ["target"]),
            row("T", [], [], ["ctor"]), row("target", ["T"], ["a"]),
            row("ctor", ["T"], []), row("a", ["T"], [], axiom=True)]
    return {"name": "root", "lean_axioms": ["a"],
            "result": {"status": "VISIBLE_GRAPH", "axioms_agree": True,
                       "graph": {"nodes": 6, "edges": 8, "visible_axioms": ["a"], "rows": rows}}}


class ClosureTests(unittest.TestCase):
    def test_valid_cycle(self):
        validate_graph(fixture())

    def test_invalid_graphs(self):
        mutations = (
            lambda r: r["result"]["graph"].update(nodes=5),
            lambda r: r["result"]["graph"].update(edges=9),
            lambda r: r["result"]["graph"]["rows"][1]["value_refs"].append("ghost"),
            lambda r: r["result"]["graph"]["rows"][1]["value_refs"].append("target"),
            lambda r: r["result"]["graph"]["rows"][0].update(name="different"),
            lambda r: r["result"]["graph"]["rows"][0].update(value_refs=[], has_value=False),
            lambda r: r["result"]["graph"].update(visible_axioms=[]),
            lambda r: r["result"].update(axioms_agree=False),
            lambda r: r["result"].update(status="LIMIT"),
        )
        for mutate in mutations:
            with self.subTest(mutate=mutate):
                row = copy.deepcopy(fixture())
                mutate(row)
                with self.assertRaises(ValueError):
                    validate_graph(row)

    def test_explicit_incomplete_results(self):
        for result in ({"status": "LIMIT"}, {"status": "MISSING", "missing": "hidden"}):
            validate_graph({"name": "root", "lean_axioms": [], "result": result})
        row = fixture()
        row["lean_axioms"].append("hidden")
        row["result"]["axioms_agree"] = False
        validate_graph(row)


    def test_strict_types_and_flags(self):
        mutations = (
            lambda r: r.update(name=""),
            lambda r: r.update(lean_axioms="a"),
            lambda r: r.update(lean_axioms=["a", "a"]),
            lambda r: r.update(lean_axioms=[1]),
            lambda r: r.update(extra=True),
            lambda r: r["result"].update(axioms_agree=1),
            lambda r: r["result"]["graph"].update(visible_axioms="a"),
            lambda r: r["result"]["graph"].update(visible_axioms=["a", "a"]),
            lambda r: r["result"]["graph"].update(nodes=6.0),
            lambda r: r["result"]["graph"].update(edges=8.0),
            lambda r: r["result"]["graph"].update(rows="invalid"),
            lambda r: r["result"]["graph"]["rows"][1].update(name=[]),
            lambda r: r["result"]["graph"]["rows"][1].update(type_refs=[""]),
            lambda r: r["result"]["graph"]["rows"][1].update(type_refs=[{}]),
            lambda r: r["result"]["graph"]["rows"][1].update(type_refs="T"),
            lambda r: r["result"]["graph"]["rows"][1].update(has_value=1),
            lambda r: r["result"]["graph"]["rows"][-1].update(has_value=True),
            lambda r: r["result"]["graph"]["rows"][-1].update(constructor_refs=["T"]),
            lambda r: r["result"]["graph"]["rows"][0].update(constructor_refs=["T"]),
        )
        for mutate in mutations:
            with self.subTest(mutation=mutate):
                row = copy.deepcopy(fixture())
                mutate(row)
                with self.assertRaises(ValueError):
                    validate_graph(row)

    def test_boolean_one_node_and_zero_edge(self):
        row = {"name": "root", "lean_axioms": [], "result": {
            "status": "VISIBLE_GRAPH", "axioms_agree": True, "graph": {
                "nodes": 1, "edges": 0, "visible_axioms": [], "rows": [{
                    "name": "root", "type_refs": [], "value_refs": [],
                    "constructor_refs": [], "has_value": False, "is_axiom": False,
                }]}}}
        validate_graph(row)
        for key, value in (("nodes", True), ("edges", False)):
            invalid = copy.deepcopy(row)
            invalid["result"]["graph"][key] = value
            with self.assertRaises(ValueError):
                validate_graph(invalid)

    def test_duplicate_json_keys_and_non_json_numbers(self):
        for text in ('{"name":"a","name":"b"}',
                     '{"result":{"status":"LIMIT","status":"VISIBLE_GRAPH"}}',
                     '{"graph":{"nodes":1,"nodes":2}}',
                     '{"nodes":NaN}', '{"edges":Infinity}'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                decode_row(text)
        self.assertEqual(decode_row('{"status":"LIMIT"}'), {"status":"LIMIT"})

    def test_incomplete_exact_schema(self):
        for result in ({"status":"LIMIT","extra":0},
                       {"status":"MISSING","missing":""},
                       {"status":"MISSING","missing":False},
                       {"status":"MISSING","missing":"x","graph":None}):
            with self.subTest(result=result), self.assertRaises(ValueError):
                validate_graph({"name":"root","lean_axioms":[],"result":result})


    def test_cache_inventory_hashes_and_limits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "B.olean").write_bytes(b"b")
            (root / "A.olean.private").write_bytes(b"abc")
            (root / "ignore.txt").write_bytes(b"ignored")
            paths = os.pathsep.join((str(root), str(root / "absent")))
            result = cache_inventory(paths)
            self.assertEqual((result["files"], result["bytes"]), (2, 4))
            self.assertEqual(result["roots"][0]["files"][0], {
                "path": "A.olean.private", "bytes": 3,
                "sha256": hashlib.sha256(b"abc").hexdigest(),
            })
            self.assertFalse(result["roots"][1]["present"])
            self.assertEqual(cache_inventory(paths, max_files=2, max_bytes=4), result)
            for opts in ({"max_files": 1}, {"max_bytes": 3}):
                with self.assertRaises(ValueError):
                    cache_inventory(paths, **opts)
            (root / "B.olean").write_bytes(b"c")
            self.assertNotEqual(cache_inventory(paths), result)
            (root / "link.olean").symlink_to(root / "B.olean")
            with self.assertRaises(ValueError):
                cache_inventory(paths)


    def test_cache_inventory_rejects_ancestor_links_and_bounds_all_entries(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib = root / "real" / "lib"
            lib.mkdir(parents=True)
            (lib / "a.olean").write_bytes(b"a")
            (lib / "ignored").write_bytes(b"")
            (lib / "sub").mkdir()
            (lib / "sub" / "another.txt").write_bytes(b"")
            expected = cache_inventory(str(lib))
            self.assertEqual(cache_inventory(str(lib), max_entries=4), expected)
            with self.assertRaises(ValueError):
                cache_inventory(str(lib), max_entries=3)
            alias = root / "alias"
            alias.symlink_to(root / "real", target_is_directory=True)
            for path in (alias / "lib", alias / "missing", root / "real" / ".." / "real" / "lib"):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    cache_inventory(str(path))
            (lib / "link").symlink_to(lib / "sub", target_is_directory=True)
            with self.assertRaises(ValueError):
                cache_inventory(str(lib))
