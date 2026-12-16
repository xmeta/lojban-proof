import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from report import encode, report

DEMO = Path(__file__).with_name("demo.lp")
DATA = DEMO.read_bytes().replace(b"\r\n", b"\n")


def entries(data):
    return {d["id"]: d for d in json.loads(report(data))["declarations"]}


class Audit(unittest.TestCase):
    def test_line_endings(self):
        expected = report(DATA)
        for separator in (b"\n", b"\r\n"):
            body = DATA.removesuffix(b"\n").replace(b"\n", separator)
            self.assertEqual(report(body), expected)
            self.assertEqual(report(body + separator), expected)
            with self.assertRaises(ValueError):
                report(body + separator * 2)
        for byte in (*range(10), *range(11, 32), 127):
            with self.subTest(byte=byte), self.assertRaises(ValueError):
                report(DATA.replace(b"\n", bytes([byte]), 1))

    def test_named_closure(self):
        rows = entries(DATA)
        self.assertEqual(rows["thm"]["direct"], ["A", "lemma"])
        self.assertEqual(rows["thm"]["assumptions"], ["A", "a"])
        self.assertEqual(rows["closed"]["assumptions"], [])
        self.assertEqual(rows["a"]["kind"], "Axiom")
        self.assertEqual(rows["A"]["kind"], "Parameter")

    def test_independent_ordinal_and_node_numbering(self):
        rows = entries(DATA)
        other = entries(DATA.replace(b"post A", b"post B 1 other 0\npost A"))
        other.pop("B")
        self.assertEqual(rows, other)
        self.assertEqual(rows, entries(DATA.replace(b"def closed 1 example:5 7 9",
                                                     b"lam 0 8\ndef closed 1 example:5 7 10")))

    def test_dependency_invalidation(self):
        rows = entries(DATA)
        for old, new in [(b"post a 1", b"post a 2"), (b"example:2", b"other")]:
            after = entries(DATA.replace(old, new))
            self.assertEqual({k for k in rows if rows[k] != after[k]}, {"a", "lemma", "thm"})
        changed = entries(DATA.replace(b"example:4 1 3", b"example:4 1 2"))
        self.assertNotEqual(rows["thm"]["hash"], changed["thm"]["hash"])

    def test_rejection(self):
        for bad in [b"post A 2 x 0", b"global missing", b"opaque x 1 x 0",
                    b"pi 10 0", b"post bad 01 x 0"]:
            with self.assertRaises(ValueError):
                report(DATA + bad + b"\n")
        with self.assertRaises(subprocess.CalledProcessError):
            report(DATA.replace(b"example:4 1 3", b"example:4 1 0"))

    def test_cli_recomputes(self):
        cmd = [sys.executable, str(DEMO.with_name("report.py")), str(DEMO)]
        original = subprocess.check_output(cmd)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "claim"
            claim = json.loads(original)
            claim["declarations"][-1]["assumptions"] = []
            for body in [original, b"", original + b"x", encode(claim) + b"\n",
                         original.replace(claim["declarations"][0]["hash"].encode(), b"0" * 64)]:
                path.write_bytes(body)
                result = subprocess.run(cmd + ["--check", str(path)], capture_output=True)
                self.assertEqual(result.returncode == 0, body == original)
                if body != original:
                    self.assertEqual(result.stdout, b"")
