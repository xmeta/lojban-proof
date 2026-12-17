#!/usr/bin/env python3
"""Run fixed synthetic search corpus in separate processes (Linux GNU time)."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCENARIOS = ("direct", "mixed", "large", "deep", "wide-miss")
FIELDS = ("scenario", "repeat", "mode", "cases", "hits", "misses",
          "attempts_per_pass", "iterations", "elapsed_ns", "peak_rss_kib")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--iterations", type=int, default=100)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not 1 <= args.repeats <= 100 or not 1 <= args.iterations <= 10000:
        parser.error("repeats 1..100, iterations 1..10000")
    subprocess.run(["cargo", "build", "--locked", "--offline", "--release",
                    "--example", "search_benchmark"], cwd=ROOT, check=True)
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    if not target.is_absolute():
        target = ROOT / target
    exe = target / "release/examples/search_benchmark"
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        rss = Path(tmp) / "rss"
        for scenario in SCENARIOS:
            for repeat in range(args.repeats):
                modes = ("baseline", "pruned") if repeat % 2 == 0 else ("pruned", "baseline")
                pair = {}
                for mode in modes:
                    result = subprocess.run(
                        ["/usr/bin/time", "-f", "%M", "-o", str(rss),
                         str(exe), mode, scenario, str(args.iterations)],
                        cwd=ROOT, check=True, capture_output=True, text=True, timeout=180)
                    values = [int(v) for v in result.stdout.strip().split(",")]
                    cases, hits, misses, attempts, iterations, elapsed = values
                    if hits + misses != cases or iterations != args.iterations or elapsed <= 0:
                        raise ValueError("invalid benchmark result")
                    peak = int(rss.read_text().strip())
                    if peak <= 0:
                        raise ValueError("invalid peak RSS")
                    pair[mode] = (cases, hits, misses)
                    rows.append([scenario, repeat, mode, *values, peak])
                if pair["baseline"] != pair["pruned"]:
                    raise ValueError("different outcomes")
    # Refuse to overwrite any previous raw run. Write only after all pairs passed.
    with args.output.open("x", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows(rows)


if __name__ == "__main__":
    main()
