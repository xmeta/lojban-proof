import contextlib
from io import StringIO
import os
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import proof
from runner import MAX_OUTPUT, OutputLimit, _wait_bounded, run_bounded


class Runner(unittest.TestCase):
    def test_bounded_wait_kills_a_stuck_launcher(self):
        class Process:
            def __init__(self):
                self.alive = True
                self.wait_timeouts = []

            def wait(self, timeout=None):
                self.wait_timeouts.append(timeout)
                if self.alive:
                    raise subprocess.TimeoutExpired("checker", timeout)
                return 0

            def kill(self):
                self.alive = False

        process = Process()
        self.assertEqual(_wait_bounded(process), 0)
        self.assertEqual(process.wait_timeouts, [5, 1])

    def test_bounded_wait_reports_unstoppable_launcher(self):
        class Process:
            def wait(self, timeout=None):
                raise subprocess.TimeoutExpired("checker", timeout)

            def kill(self):
                pass

        with self.assertRaisesRegex(OSError, "did not exit after forced termination"):
            _wait_bounded(Process())

    def test_boundary_and_stderr(self):
        code, output = run_bounded(
            [sys.executable, "-c", "import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())"],
            b"a" * MAX_OUTPUT, timeout=10)
        self.assertEqual((code, len(output)), (0, MAX_OUTPUT))
        with self.assertRaises(OutputLimit):
            run_bounded([sys.executable, "-c",
                         f"import sys; sys.stderr.buffer.write(b'x' * {MAX_OUTPUT + 1})"],
                        b"", timeout=10)

    def test_timeout_stops_descendant(self):
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp, "running")
            child = (
                "import pathlib,sys,time\n"
                "p=pathlib.Path(sys.argv[1])\n"
                "for i in range(300):\n"
                "    with p.open('ab') as f: f.write(b'x')\n"
                "    time.sleep(0.05)\n")
            parent = (
                "import subprocess,sys,time\n"
                "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]])\n"
                "time.sleep(20)")
            with self.assertRaises(subprocess.TimeoutExpired):
                run_bounded([sys.executable, "-c", parent, child, str(marker)], b"", timeout=2)
            size = marker.stat().st_size
            self.assertGreater(size, 0)
            time.sleep(0.3)
            self.assertEqual(marker.stat().st_size, size)

    def test_normal_exit_stops_descendant_with_closed_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp, "running")
            stop = Path(tmp, "stop")
            child = (
                "import pathlib,sys,time\n"
                "p,stop=map(pathlib.Path,sys.argv[1:])\n"
                "for i in range(300):\n"
                "    if stop.exists(): break\n"
                "    with p.open('ab') as f: f.write(b'x')\n"
                "    time.sleep(0.03)\n")
            parent = (
                "import pathlib,subprocess,sys,time\n"
                "subprocess.Popen([sys.executable,'-c',*sys.argv[1:]],"
                "stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)\n"
                "while not pathlib.Path(sys.argv[2]).exists(): time.sleep(0.01)\n")
            try:
                self.assertEqual(run_bounded(
                    [sys.executable, "-c", parent, child, str(marker), str(stop)],
                    b"", timeout=10), (0, b""))
                size = marker.stat().st_size
                self.assertGreater(size, 0)
                time.sleep(0.3)
                self.assertEqual(marker.stat().st_size, size)
            finally:
                stop.touch()

    @unittest.skipIf(os.name == "nt", "POSIX closed file descriptors")
    def test_closed_output_preserves_checker_exit_status(self):
        self.assertEqual(run_bounded(
            [sys.executable, "-c", "import os,time; os.close(1); os.close(2); time.sleep(0.1); os._exit(17)"],
            b"", timeout=10), (17, b""))

    @unittest.skipIf(os.name == "nt", "POSIX process group and signals")
    def test_posix_status_and_inherited_output_cleanup(self):
        self.assertEqual(run_bounded(
            [sys.executable, "-c", "import os,signal; os.kill(os.getpid(),signal.SIGTERM)"],
            b"", timeout=10), (-signal.SIGTERM, b""))
        self.assertEqual(run_bounded(["/nonexistent-checker"], b"", timeout=10), (127, b""))
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp, "running")
            stop = Path(tmp, "stop")
            child = (
                "import pathlib,sys,time\n"
                "p,stop=map(pathlib.Path,sys.argv[1:])\n"
                "for i in range(300):\n"
                "    if stop.exists(): break\n"
                "    with p.open('ab') as f: f.write(b'x')\n"
                "    time.sleep(0.03)\n")
            parent = (
                "import pathlib,subprocess,sys,time\n"
                "subprocess.Popen([sys.executable,'-c',*sys.argv[1:]])\n"
                "while not pathlib.Path(sys.argv[2]).exists(): time.sleep(0.01)\n"
                "print('done',flush=True)\n")
            try:
                self.assertEqual(run_bounded(
                    [sys.executable, "-c", parent, child, str(marker), str(stop)],
                    b"", timeout=3), (0, b"done\n"))
                size = marker.stat().st_size
                self.assertGreater(size, 0)
                time.sleep(0.3)
                self.assertEqual(marker.stat().st_size, size)
            finally:
                stop.touch()

    def test_missing_checker(self):
        with patch.dict("os.environ", {"PATH": ""}):
            self.assertEqual(proof.check("P", []).status, "UNAVAILABLE")

    def test_output_limit_cannot_certify(self):
        with patch("proof.run_bounded", side_effect=OutputLimit):
            self.assertEqual(proof.check("P", []).status, "LIMIT")

    def test_heartbeat_with_apparent_clean_audit(self):
        report = "error: maximum number of heartbeats (1) has been reached\n" + proof.AUDIT + "\n"
        self.assertEqual(proof.classify(1, report).status, "LIMIT")

    def test_retry_keeps_accepted_steps(self):
        results = [proof.Result("OPEN", "P -> P"), proof.Result("OPEN", "P"),
                   proof.Result("LIMIT", "timeout"), proof.Result("UNAVAILABLE", "missing"),
                   proof.Result("VERIFIED", proof.AUDIT)]
        commands = StringIO("intro h0\nexact h0\nexact h0\nshow\nexact h0\n")
        out, err = StringIO(), StringIO()
        with patch("proof.check", side_effect=results) as check, patch("sys.stdin", commands), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            self.assertEqual(proof.main(["start", "P -> P"]), 0)
        for call in check.call_args_list[-3:]:
            self.assertEqual(call.args[1], ["intro h0", "exact h0"])
        self.assertIn("LIMIT", err.getvalue())
        self.assertIn("UNAVAILABLE", err.getvalue())
        self.assertIn("Replay:\nP -> P\nintro h0\nexact h0\n", out.getvalue())


class RealLean(unittest.TestCase):
    def test_heartbeat(self):
        source = b"set_option maxHeartbeats 1\ntheorem sessionProof (P : Prop) : P -> P := by\n  intro h\n  exact h\n#print axioms sessionProof\n"
        code, log = run_bounded(["elan", "run", proof.TOOLCHAIN, "lean", "--stdin"], source)
        self.assertEqual(proof.classify(code, log.decode()).status, "LIMIT", log)


if __name__ == "__main__":
    unittest.main()
