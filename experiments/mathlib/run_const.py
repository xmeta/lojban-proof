"""Offline reference reproof, separate from the historical PolyIR v2 run."""
import os
from pathlib import Path
import subprocess
import sys

from corpus import HERE, require
from run_closure import require_pinned_version, run_stage
from run_extract import TOOLCHAIN, check_environment
from run_poly_ir import compile_ir


def run(source, out):
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}
    if source == "--smoke":
        lean = subprocess.check_output(
            ["elan", "which", "lean"], env=env, timeout=15).decode().strip()
        version = subprocess.check_output([lean, "--version"], timeout=15).decode().strip()
        env["LEAN_PATH"] = str(out)
        driver, marker = "ConstSmoke.lean", "LP_INJECTIONS_SMOKE_OK"
    else:
        _, _, lean, version, path = check_environment(Path(source).resolve())
        env["LEAN_PATH"] = os.pathsep.join((str(out), path))
        driver, marker = "ConstMathlib.lean", "LP_INJECTIONS_MATHLIB_OK"
    require_pinned_version(version)
    out.mkdir(parents=True, exist_ok=False)
    compile_ir(lean, env, out)
    for module in ("ClosureAudit", "ConstWitness"):
        run_stage([lean, "--root=" + str(HERE), "-o", str(out / (module + ".olean")),
                   str(HERE / (module + ".lean"))], HERE, env, out, module, 240)
    run_stage([lean, str(HERE / driver)], HERE, env, out, "check", 240)
    require((out / "check.log").read_text(encoding="utf-8").splitlines() == [marker],
            "unexpected injection check output")
    print(marker)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: run_const.py --smoke|MATHLIB_CHECKOUT NEW_OUTPUT_DIRECTORY")
    run(sys.argv[1], Path(sys.argv[2]).resolve())
