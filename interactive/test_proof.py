import contextlib
from io import StringIO
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import proof


class Syntax(unittest.TestCase):
    def test_precedence(self):
        self.assertTrue(proof.statement("P -> Q -> R").endswith("(P -> (Q -> R)) := by"))
        self.assertTrue(proof.statement("n + m * 2 = k").endswith("((n + (m * 2)) = k) := by"))

    def test_closed_language(self):
        for text in ["sorry", "P := by admit", "n", "P -> 1", "n = P",
                     "P --", "P\n#eval", "P Q", "( P", "P ->", "1 = 1 = 1",
                     "( " * 33 + "P" + " )" * 33, "P" * 1025]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                proof.statement(text)
        for text in ["exact sorry", "admit", "intro h2;skip", "apply Classical.choice",
                     "rewrite h0]", "rfl\n#eval", "induction P", "intro h16"]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                proof.tactic(text)

    def test_replay_limits(self):
        for text in ["", "P\n" + "rfl\n" * 65, "P" * 1025, "P\n\n"]:
            with self.assertRaises(ValueError):
                proof.replay(StringIO(text))

    def test_exact_audit(self):
        for code, report in [(1, proof.AUDIT + "\n"), (0, ""),
                             (0, "'sessionProof' depends on axioms: [sorryAx]\n"),
                             (0, proof.AUDIT + "\nwarning\n")]:
            self.assertEqual(proof.classify(code, report).status, "REJECTED")

    def test_long_line_keeps_session(self):
        def fake(goal, steps):
            done = steps == ["intro h0", "exact h0"]
            return proof.Result("VERIFIED" if done else "OPEN", "goal")
        # Lengths around the reader's chunk size: the rejected line must be
        # dropped whole, and the next command must not be dropped with it.
        long_lines = ["x" * (proof.MAX_LINE + extra) for extra in (1, 2, 3, 100)]
        long_lines.append("x" * proof.MAX_LINE + "\r")
        for line in long_lines:
            with self.subTest(length=len(line)):
                commands = "intro h0\n" + line + "\nexact h0\n"
                output, error = StringIO(), StringIO()
                with patch("proof.check", side_effect=fake), \
                        patch("sys.stdin", StringIO(commands)), \
                        contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
                    result = proof.interactive("P -> P")
                self.assertEqual(result.status, "VERIFIED")
                self.assertIn("INVALID line limit", error.getvalue())
                self.assertIn("Replay:\nP -> P\nintro h0\nexact h0\n", output.getvalue())

    def test_timeout(self):
        with patch("proof.run_bounded", side_effect=subprocess.TimeoutExpired("lean", 120)):
            self.assertEqual(proof.check("P", []).status, "LIMIT")


class Lean(unittest.TestCase):
    def test_library(self):
        directory = Path(__file__).parent / "proofs"
        paths = sorted(directory.glob("*.proof"))
        self.assertGreaterEqual(len(paths), 3)
        for path in paths:
            with self.subTest(path=path), path.open(encoding="utf8") as stream:
                self.assertEqual(proof.replay(stream), proof.Result("VERIFIED", proof.AUDIT))

    def test_incomplete_induction(self):
        result = proof.check("0 + n = n", ["induction n"])
        self.assertEqual(result.status, "OPEN", result.detail)
        self.assertIn("case zero", result.detail)
        self.assertIn("case succ", result.detail)

    def test_false_implication(self):
        result = proof.check("P -> Q", ["intro h0", "exact h0"])
        self.assertEqual(result.status, "REJECTED", result.detail)
        self.assertIn("type mismatch", result.detail.lower())

    def test_recovery_and_undo(self):
        commands = "intro h0\nundo\nintro h1\nexact h0\nshow\nexact h1\n"
        output, error = StringIO(), StringIO()
        with patch("sys.stdin", StringIO(commands)), contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
            result = proof.interactive("P -> P")
        self.assertEqual(result.status, "VERIFIED", result.detail)
        self.assertIn("REJECTED", error.getvalue())
        self.assertIn("Replay:\nP -> P\nintro h1\nexact h1\n", output.getvalue())

    def test_eof_is_not_success(self):
        with patch("sys.stdin", StringIO("")), contextlib.redirect_stdout(StringIO()):
            self.assertEqual(proof.main(["start", "P"]), 3)


if __name__ == "__main__":
    unittest.main()
