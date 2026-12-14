"""Run fixed Mathlib extraction with a bounded process and explicit evidence.

Requires an already prepared local Mathlib checkout/cache. No package update
or cache download is performed by this script. Linux only (GNU time).
"""
import hashlib
import json
import os
import pathlib
import signal
import subprocess
import sys
import time

from corpus import HERE, NAMES, load, require, source_baseline

TOOLCHAIN = "leanprover/lean4:v4.35.0"


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], timeout=15).decode().strip()


def check_environment(root):
    manifest = load()
    require(git(root, "rev-parse", "HEAD") == manifest["mathlib_revision"], "Mathlib revision")
    require(not git(root, "status", "--porcelain", "--untracked-files=no"), "dirty Mathlib checkout")
    baseline = source_baseline(root)
    lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = []
    for p in lock["packages"]:
        path = root / lock["packagesDir"] / p["name"]
        actual = git(path, "rev-parse", "HEAD")
        require(actual == p["rev"], f"dependency revision mismatch: {p['name']}")
        require(not git(path, "status", "--porcelain", "--untracked-files=no"), f"dirty dependency: {p['name']}")
        packages.append({"name": p["name"], "revision": actual, "url": p["url"]})
    # Query the installed toolchain directly. No implicit elan update.
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=root, timeout=15).decode().strip()
    version = subprocess.check_output([lean, "--version"], timeout=15).decode().strip()
    require("version 4.35.0," in version, "Lean version")
    # The pinned Lake package layout is explicit. All required compiled
    # modules must already be present, so lean cannot fetch dependencies.
    libdirs = [root / ".lake/build/lib/lean"]
    libdirs.extend(root / lock["packagesDir"] / p["name"] / ".lake/build/lib/lean" for p in lock["packages"])
    for module in manifest["modules"]:
        require((libdirs[0] / (module["module"].replace(".", "/") + ".olean")).is_file(),
                f"missing cached module: {module['module']}")
    return baseline, packages, lean, version, os.pathsep.join(map(str, libdirs))


def run(root, out):
    baseline, packages, lean, version, lean_path = check_environment(root)
    out.mkdir(parents=True, exist_ok=False)
    extract = HERE / "Extract.lean"
    env = {**os.environ, "LEAN_PATH": lean_path}
    start = time.monotonic()
    command = ["/usr/bin/time", "-f", "%e %M", "-o", str(out / "time.txt"),
               lean, str(extract)]
    with (out / "raw.log").open("wb") as stdout, (out / "stderr.log").open("wb") as stderr:
        proc = subprocess.Popen(command, cwd=root, env=env, stdout=stdout, stderr=stderr,
                                start_new_session=True)
        try:
            code = proc.wait(timeout=180)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            code = 124
    evidence = {"lean_version": version, "packages": packages, "exit_code": code,
                "extract_sha256": hashlib.sha256(extract.read_bytes()).hexdigest(),
                "wall_seconds": time.monotonic() - start}
    if (out / "time.txt").exists():
        fields = (out / "time.txt").read_text().split()
        if len(fields) == 2:
            evidence["elapsed_seconds"] = float(fields[0])
            evidence["peak_rss_bytes"] = int(fields[1]) * 1024
    (out / "run.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    require(code == 0, f"extractor exit {code}; see raw.log/stderr.log")
    rows = []
    for line in (out / "raw.log").read_text(encoding="utf-8").splitlines():
        if line.startswith("LP_EXTRACT "):
            rows.append(json.loads(line.removeprefix("LP_EXTRACT ")))
    require(tuple(r["name"] for r in rows) == NAMES, "missing/duplicate/unexpected extraction rows")
    for expected, row in zip(baseline["results"], rows):
        require(row["kind"] == ("theorem" if expected["kind"] == "theorem" else "inductive"), "declaration kind")
        expected["elaborated_type"] = "EXTRACTED"
        expected["type_repr_sha256"] = hashlib.sha256(row["type_repr"].encode()).hexdigest()
        expected["level_parameters"] = row["level_parameters"]
        expected["type_constants"] = row["type_constants"]
        expected["value_present"] = row["value_present"]
        expected["value_constants"] = row["value_constants"]
        expected["original_axioms"] = row["original_axioms"]
        expected["reference_reproof"] = row["reference_reproof"]
        # These are upstream-type reproofs only, not conversion successes.
    baseline["run"] = evidence
    baseline["raw_log_sha256"] = hashlib.sha256((out / "raw.log").read_bytes()).hexdigest()
    (out / "results.json").write_text(json.dumps(baseline, ensure_ascii=False, indent=2) + "\n",
                                     encoding="utf-8")
    print(f"extracted {len(rows)} fixed declarations; reference reproofs: "
          f"{sum(r['reference_reproof']['status'] == 'LEAN_REPROVED_ORIGINAL_TYPE' for r in rows)}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: run_extract.py MATHLIB_CHECKOUT NEW_OUTPUT_DIRECTORY")
    run(pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve())
