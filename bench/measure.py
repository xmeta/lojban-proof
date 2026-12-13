"""Linux process-level comparison on a fixed, independently labelled corpus."""
import csv
import hashlib
from pathlib import Path
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "bench/candidates.tsv"
PIN = "leanprover/lean4:v4.35.0"


def render(goal, candidate):
    # Independent translator for the frozen benchmark, never splice raw text.
    def formula(tokens):
        word = next(tokens)
        if word == "imp":
            return f"({formula(tokens)} -> {formula(tokens)})"
        if word in ("P", "Q", "R"):
            return word
        raise ValueError("unknown type")

    def term(tokens, depth):
        word = next(tokens)
        if word == "lam":
            return f"(fun (h{depth} : {formula(tokens)}) => {term(tokens, depth+1)})"
        if word == "app":
            return f"({term(tokens, depth)} {term(tokens, depth)})"
        if word.isascii() and word.isdigit() and int(word) < depth:
            return f"h{depth-1-int(word)}"
        raise ValueError("unknown term")

    left, right = iter(goal.split()), iter(candidate.split())
    ty, proof = formula(left), term(right, 0)
    if next(left, None) or next(right, None):
        raise ValueError("trailing tokens")
    source = ("set_option warningAsError true\nset_option linter.unusedVariables false\n"
              f"theorem checkedProof (P Q R : Prop) : {ty} := {proof}\n"
              "#print axioms checkedProof\n")
    return proof, source


def measure(engine, command, data, directory):
    report = directory / "peak"
    report.unlink(missing_ok=True)
    start = time.perf_counter_ns()
    result = subprocess.run(["/usr/bin/time", "-q", "-f", "%M", "-o", report, *command],
                            input=data.encode(), capture_output=True, timeout=120, cwd=directory)
    elapsed = time.perf_counter_ns() - start
    rss = int(report.read_text().strip())
    if rss <= 0:
        raise RuntimeError("missing peak RSS")
    out, err = result.stdout.decode(), result.stderr.decode()
    if engine == "rust":
        ok = result.returncode == 0 and out == "VERIFIED\n" and not err
        rejected = result.returncode == 1 and not out and err == "REJECTED TypeMismatch\n"
    else:
        ok = (result.returncode == 0 and not err and
              out == "'checkedProof' does not depend on any axioms\n")
        errors = [line for line in out.splitlines() if "error:" in line]
        rejected = (result.returncode == 1 and not err and bool(errors) and
                    all(re.search(r"error: (application )?type mismatch", line, re.I)
                        for line in errors))
    if not (ok or rejected):
        raise RuntimeError(f"unexpected {engine} result {result.returncode}: {out} {err}")
    return int(ok), elapsed, rss


def summarize(rows):
    metrics = {}
    for engine in ["rust", "lean"]:
        sample = [r for r in rows if r["engine"] == engine]
        matches = sum(r["expected"] == r["accepted"] for r in sample)
        false = sum(not r["expected"] and r["accepted"] for r in sample)
        positives = [r for r in sample if r["expected"]]
        success = sum(r["accepted"] for r in positives)
        print(engine, f"correct={matches}/{len(sample)} proved={success}/{len(positives)} false_accept={false}")
        if matches != len(sample):
            raise RuntimeError("verdict mismatch")
        metrics[engine] = (
            statistics.median(r["wall_ns"] for r in sample),
            max(r["peak_kib"] for r in sample),
            sum(r["proof_bytes"] for r in positives),
            sum(r["proof_tokens"] for r in positives))
        print("median ns, max KiB, accepted proof bytes and lexical tokens:", metrics[engine])
    def dominates(a, b):
        return all(x <= y for x, y in zip(a, b)) and a != b
    frontier = [k for k,v in metrics.items() if not any(dominates(w,v) for w in metrics.values())]
    print("Observed non-dominated engines:", frontier)


def run(output, rounds):
    rust = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")).resolve() / "release/examples/check_candidate"
    prefix = subprocess.check_output(["elan", "run", PIN, "lean", "--print-prefix"], text=True).strip()
    lean = Path(prefix) / "bin/lean"
    lean_version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.35.0," not in lean_version:
        raise RuntimeError(lean_version)
    digest = hashlib.sha256(CORPUS.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if digest != "c73cd92e288ac00742c454b478b4f9c64b6d9506c767d5801acbe9c16041ce87":
        raise ValueError("corpus changed; reevaluate labels before updating the pin")
    cases = list(csv.reader(CORPUS.read_text(encoding="ascii").splitlines(), delimiter="\t"))
    if len(cases) != 10 or len({row[0] for row in cases}) != 10 or sum(int(row[1]) for row in cases) != 6:
        raise ValueError("unexpected corpus")
    print(platform.platform(), lean_version, subprocess.check_output(["rustc","-V"],text=True).strip())
    print("corpus SHA256", digest)
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(rounds):
            for j, (name, label, goal, candidate) in enumerate(cases):
                proof, source = render(goal, candidate)
                jobs = [("rust", [rust, goal], candidate, candidate),
                        ("lean", [lean, "--stdin"], source, proof)]
                if (i+j) % 2:
                    jobs.reverse()
                for engine, command, data, text in jobs:
                    accepted, ns, rss = measure(engine, command, data, Path(tmp))
                    rows.append(dict(round=i+1, case=name, engine=engine, expected=int(label),
                                     accepted=accepted, wall_ns=ns, peak_kib=rss,
                                     proof_bytes=len(text.encode()),
                                     proof_tokens=len(re.findall(r"->|=>|\w+|[^\w\s]", text))))
    with output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summarize(rows)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 bench/measure.py OUTPUT.csv")
    run(Path(sys.argv[1]), 3)
