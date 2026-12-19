"""Experimental statement roundtrip with mandatory PEG and kernel checks."""
import json
import os
import subprocess
from pathlib import Path
import sys

from corpus import HERE, MANIFEST, load, require
from poly_surface import parse, sentence
from run_closure import decode_row, require_pinned_version, run_stage
from run_eval_apply_slice import PEG_REVISION, build_peg
from run_extract import check_environment
from run_poly_ir import TARGETS, compile_ir, sha

NAMES = (*TARGETS, "Nat.succ_injective", "AddConstMapClass.semiconj")
FIXTURES = HERE / "surface-v0"


def rows(path, prefix):
    lines = path.read_text(encoding="utf8").splitlines()
    require(len(lines) == len(NAMES) and all(s.startswith(prefix) for s in lines), "output")
    data = [decode_row(s[len(prefix):]) for s in lines]
    require(tuple(r["name"] for r in data) == NAMES, "target order")
    return data


def verify_lines(probe, source, out, name):
    lines = source.split("\n")
    run_stage([str(probe), *lines], HERE, dict(os.environ), out, name, 60)
    log = (out / (name + ".log")).read_text(encoding="utf8")
    observed = [line for line in log.splitlines() if line.startswith("SOURCE\t")]
    expected = [f"SOURCE\t{s}\t{len(s)}/{len(s)}\tlimit=false\ttruncated=false" for s in lines]
    require(observed == expected, "incomplete PEG parse")
    return observed


def replay_peg(peg, out):
    out.mkdir(parents=True, exist_ok=False)
    probe = build_peg(peg, out)
    for row in rows(FIXTURES / "export.log", "EXPORT "):
        name = row["name"]
        source = (FIXTURES / (name + ".lojban")).read_text(encoding="ascii")
        require(parse(source) == row["term"], "fixture changed")
        verify_lines(probe, source, out, "peg-" + name)


def reject_changed_binder(driver, root, env, probe, out):
    name = NAMES[0]
    source = (out / (name + ".lojban")).read_text(encoding="ascii")
    changed = source.replace("mipri", "jarco", 1)
    require(changed != source, "missing implicit binder")
    verify_lines(probe, changed, out, "negative-peg")
    negative = out / "negative"
    negative.mkdir()
    (negative / (name + ".json")).write_text(json.dumps(parse(changed)), encoding="ascii")
    result = subprocess.run(driver, cwd=root, env=dict(env, LP_SURFACE_DIR=str(negative)),
                            capture_output=True, timeout=240, check=False)
    (out / "negative.log").write_bytes(result.stdout)
    require(result.returncode == 1 and not result.stderr and
            len(result.stdout.splitlines()) == 1 and
            result.stdout.decode().strip().endswith("error: changed statement: " + name),
            "expected exact statement rejection")


def run(root, peg, out):
    _, packages, lean, version, path = check_environment(root)
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(out), path)))
    env.pop("LP_SURFACE_DIR", None)
    compile_ir(lean, env, out)
    for module in ("ClosureAudit", "ConstWitness"):
        run_stage([lean, "--root=" + str(HERE), "-o", str(out / (module + ".olean")),
                   str(HERE / (module + ".lean"))], HERE, env, out, module, 240)
    driver = [lean, str(HERE / "Surface.lean")]
    run_stage(driver, root, env, out, "export", 240)
    exported = rows(out / "export.log", "EXPORT ")
    probe = build_peg(peg, out)
    reports = []
    for row in exported:
        name = row["name"]
        source = out / (name + ".lojban")
        source.write_text(sentence(row["term"]), encoding="ascii")
        text = source.read_text(encoding="ascii")
        reports.extend(verify_lines(probe, text, out, "peg-" + name))
        term = parse(text)
        require(term == row["term"], "changed surface term")
        (out / (name + ".json")).write_text(json.dumps(term), encoding="ascii")
    (out / "peg.log").write_text("\n".join(reports) + "\n", encoding="ascii")
    env["LP_SURFACE_DIR"] = str(out)
    run_stage(driver, root, env, out, "check", 240)
    checked = rows(out / "check.log", "CHECK ")
    require(all(len(r["graphs"]) == 2 and r["proof"] for r in checked), "missing audits")
    reject_changed_binder(driver, root, env, probe, out)
    manifest = load()
    results = [{"name": c["name"], "rust": "NOT_RUN",
                "surface": "EXPERIMENTAL_KERNEL_CHECKED" if c["name"] in NAMES else "NOT_RUN"}
               for module in manifest["modules"] for c in module["candidates"]
               if c["kind"] in ("lemma", "theorem")]
    require(len(results) == 17 and set(NAMES) <= {r["name"] for r in results}, "manifest")
    summary = {"profile": "poly-surface-v0", "manifest_sha256": sha(MANIFEST),
               "mathlib": manifest["mathlib_revision"], "peg": PEG_REVISION,
               "lean": version, "packages": packages, "results": results,
               "sources": {p: sha(HERE / p) for p in (
                   "PolyIR.lean", "ClosureAudit.lean", "ConstWitness.lean", "Surface.lean",
                   "poly_surface.py", "run_surface.py", "run_eval_apply_slice.py",
                   "run_poly_ir.py", "run_closure.py", "run_extract.py", "corpus.py",
                   "../flp1/src/probe.rs", "../flp0/peg.sha256")},
               "files": {p.name: sha(p) for p in sorted(out.iterdir())
                         if p.name in ("export.log", "check.log", "peg.log") or
                         p.suffix in (".lojban", ".json")}}
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")
    print("Experimental surface checks passed:", len(checked), "of 17. No ledger update.")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: run_surface.py MATHLIB_CHECKOUT|--fixtures PEG_CHECKOUT NEW_OUTPUT_DIRECTORY")
    peg, out = map(lambda s: Path(s).resolve(), sys.argv[2:])
    if sys.argv[1] == "--fixtures":
        replay_peg(peg, out)
    else:
        run(Path(sys.argv[1]).resolve(), peg, out)
