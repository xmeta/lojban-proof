import copy
import unittest

from run_closure import validate_graph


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
