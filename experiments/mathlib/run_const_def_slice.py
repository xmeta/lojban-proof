"""Experimental minimal Lojban-surface to Lean slice for Function.const_def.

This is one fixed single-target profile experiment. It adds a bounded lambda
surface form to the earlier eval_apply prototype. It is not a general
Lojban translation, not an FLP-1/PEG extension, and not a conversion success.
It does not update the fixed 17-theorem denominator or call Rust checkers.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from corpus import HERE, require
from run_extract import check_environment
from run_closure import (decode_row, object_fields, run_stage,
                         require_pinned_version)

SOURCE_PATH = HERE / "const-def-slice.lojban"
PROFILE = "const-def-minimal-v0"
SOURCE = ("ro ko'a ro ko'e ro bu'i zo'u "
          "lo ka ce'u bu'i kei cu du lo fancu be ko'e bei ko'a bei lo bu'i")
BINDERS = ("ko'a", "ko'e", "bu'i")
PEG_REVISION = "bf8760c5fbc25a64a760a59f2cd082e447a7d455"
STATUS = "EXPERIMENTAL_SLICE_KERNEL_CHECKED"
CONVERSION = "NOT_RUN"
ROW_FIELDS = ("name", "status", "lojban_conversion", "profile",
              "level_parameters", "ir_json_bytes", "ir_exact_match",
              "visible_nodes", "axioms")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_surface(source):
    """Parse exactly the bounded single-sentence profile grammar."""
    require(type(source) is str and bool(source) and source.isascii() and
            "\x00" not in source and "\n" not in source and
            "\r" not in source and "\t" not in source and
            source == source.strip(" ") and "  " not in source,
            "noncanonical surface whitespace")
    tokens = source.split(" ")
    pos = 0

    def take(word):
        nonlocal pos
        require(pos < len(tokens) and tokens[pos] == word,
                f"expected surface token: {word}")
        pos += 1

    def argument():
        nonlocal pos
        if pos < len(tokens) and tokens[pos] == "lo":
            return term()
        require(pos < len(tokens), "missing sumti")
        name = tokens[pos]
        pos += 1
        require(name in BINDERS, "unsupported sumti name")
        return ("bound", name)

    def term():
        nonlocal pos
        take("lo")
        require(pos < len(tokens), "missing term name")
        name = tokens[pos]
        pos += 1
        if name == "ka":
            take("ce'u")
            require(pos < len(tokens), "missing lambda body")
            body = tokens[pos]
            pos += 1
            require(body in BINDERS, "unsupported lambda body")
            take("kei")
            return ("lambda", body)
        if name == "fancu":
            args = []
            take("be")
            args.append(argument())
            while pos < len(tokens) and tokens[pos] == "bei":
                take("bei")
                args.append(argument())
            require(len(args) == 3, "profile requires three explicit fancu arguments")
            return ("global", "fancu", tuple(args))
        require(name in BINDERS, "unsupported term name")
        return ("bound", name)

    binders = []
    while pos < len(tokens) and tokens[pos] == "ro":
        take("ro")
        require(pos < len(tokens), "missing binder name")
        name = tokens[pos]
        pos += 1
        require(name in ("ko'a", "ko'e", "ko'i", "ko'o", "bu'a", "bu'e",
                         "bu'i", "da", "de", "di"), "unsupported binder name")
        binders.append(name)
    require(tuple(binders) == BINDERS,
            "profile binds exactly the three fixed names in order")
    take("zo'u")
    lhs = term()
    take("cu")
    take("du")
    rhs = term()
    require(pos == len(tokens), "trailing surface tokens")
    return {"binders": tuple(binders), "lhs": lhs, "rhs": rhs}


def _validate_shape(surface):
    require(type(surface) is dict and set(surface) == {"binders", "lhs", "rhs"},
            "surface record fields")
    require(surface["binders"] == BINDERS, "surface binders")
    lhs, rhs = surface["lhs"], surface["rhs"]
    require(lhs == ("lambda", "bu'i"),
            "profile left side must be lambda over a fresh alpha variable to y")
    require(rhs == ("global", "fancu", (
        ("bound", "ko'e"), ("bound", "ko'a"), ("bound", "bu'i"))),
        "profile right side must apply fancu to beta, alpha and y")


def lower_surface(surface):
    """Lower the fixed surface record to the bounded PolyIR JSON term."""
    _validate_shape(surface)
    B = lambda i: {"bound": {"index": i}}
    S = lambda i: {"sort": {"u": {"param": {"index": i}}}}
    P = lambda binding, domain, body: {
        "pi": {"binding": binding, "domain": domain, "body": body}}
    L = lambda binding, domain, body: {
        "lam": {"binding": binding, "domain": domain, "body": body}}
    A = lambda fn, arg: {"app": {"fn": fn, "arg": arg}}
    Pm = lambda i: {"param": {"index": i}}
    # Environment types from the profile's explicit binder table:
    #   ko'a : Sort u0
    #   ko'e : Sort u1
    #   bu'i : ko'e
    alpha_type = S(0)
    beta_type = S(1)
    y_type = B(0)
    # Body under [ko'a, ko'e, bu'i]: bu'i=0, ko'e=1, ko'a=2.
    eq_type = P("explicit", B(2), B(2))
    lhs = L("explicit", B(2), B(1))
    rhs = A(A(A({"global": {"levels": [Pm(1), Pm(0)],
                            "ref": "constFn"}}, B(1)), B(2)), B(0))
    eq = {"global": {"levels": [{"imax": {"u": Pm(0), "v": Pm(1)}}],
                     "ref": "eq"}}
    body = A(A(A(eq, eq_type), lhs), rhs)
    return P("implicit", alpha_type,
             P("implicit", beta_type,
               P("implicit", y_type, body)))


def canonical_term():
    source = SOURCE_PATH.read_text(encoding="utf-8")
    require(source == SOURCE + "\n", "canonical surface file changed")
    term = lower_surface(parse_surface(SOURCE))
    text = json.dumps(term, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
    require(len(text.encode("utf-8")) <= 2**20,
            "slice term byte bound")
    return term, text


def validate_row(row):
    object_fields(row, ROW_FIELDS, "const_def slice row")
    require(row["name"] == "Function.const_def", "target name")
    require(row["status"] == STATUS, "slice status")
    require(row["lojban_conversion"] == CONVERSION, "conversion status")
    require(row["profile"] == PROFILE, "profile")
    require(type(row["level_parameters"]) is int and row["level_parameters"] == 2,
            "universe arity")
    require(type(row["ir_json_bytes"]) is int and 1 <= row["ir_json_bytes"] <= 2**20,
            "IR bytes")
    require(type(row["ir_exact_match"]) is bool, "exact IR flag")
    require(type(row["visible_nodes"]) is int and 1 <= row["visible_nodes"] <= 4096,
            "visible node count")
    require(type(row["axioms"]) is list and not row["axioms"], "axioms")


def _git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=20, check=False)
    require(result.returncode == 0, f"git {' '.join(args)} failed")
    return result.stdout.decode().strip()


def verify_peg(peg, source, out):
    """Validate the surface sentence with the pinned PEG and record syntax only."""
    require(_git(peg, "rev-parse", "HEAD") == PEG_REVISION, "PEG revision")
    require(not _git(peg, "status", "--porcelain"), "dirty PEG checkout")
    checksum_file = HERE.parent / "flp0" / "peg.sha256"
    for line in checksum_file.read_text(encoding="utf-8").splitlines():
        digest, name = line.split()
        require(sha(peg / name) == digest, f"PEG checksum: {name}")
    target = out / "peg-target"
    env = dict(os.environ)
    run_stage(["cargo", "build", "--manifest-path", str(peg / "Cargo.toml"),
               "--target-dir", str(target), "--release", "--offline", "--locked",
               "--lib"], peg, env, out, "peg-build", 240)
    rlib = target / "release" / "liblojban_peg_rs.rlib"
    probe = out / "peg-probe"
    run_stage(["rustc", "--edition=2021", "-D", "warnings",
               "--extern", f"lojban_peg_rs={rlib}", str(HERE.parent / "flp1" / "src" / "probe.rs"),
               "-o", str(probe)], peg, env, out, "peg-probe-build", 120)
    run_stage([str(probe), source], peg, env, out, "peg-parse", 60)
    first = (out / "peg-parse.log").read_text(encoding="utf-8").splitlines()[0]
    expected = f"SOURCE\t{source}\t{len(source)}/{len(source)}\tlimit=false\ttruncated=false"
    require(first == expected, "PEG did not fully parse canonical surface")
    return {"status": "PEG_PARSED", "revision": PEG_REVISION,
            "bytes": len(source.encode("utf-8"))}


def run(root, out, peg=None):
    term, term_text = canonical_term()
    out.mkdir(parents=True, exist_ok=False)
    term_path = out / "slice-term.json"
    term_path.write_text(term_text, encoding="utf-8")
    peg_result = verify_peg(peg, SOURCE, out) if peg is not None else {
        "status": "NOT_RUN", "reason": "no pinned PEG checkout supplied"}
    _, packages, lean, version, lean_path = check_environment(root)
    require_pinned_version(version)
    env = {**os.environ,
           "LEAN_PATH": os.pathsep.join((str(out), lean_path)),
           "LP_CONST_DEF_SLICE_TERM": str(term_path)}
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "PolyIR.olean"),
               str(HERE / "PolyIR.lean")], HERE, env, out, "compile-ir", 240)
    run_stage([lean, "--root=" + str(HERE), "-o", str(out / "ClosureAudit.olean"),
               str(HERE / "ClosureAudit.lean")], HERE, env, out, "compile-audit", 240)
    run_stage([lean, str(HERE / "ConstDefSlice.lean")], root, env, out,
              "slice", 240)
    raw = out / "slice.log"
    rows = [decode_row(line.removeprefix("LP_CONST_DEF_SLICE "))
            for line in raw.read_text(encoding="utf-8").splitlines()
            if line.startswith("LP_CONST_DEF_SLICE ")]
    require(len(rows) == 1, "expected one slice row")
    validate_row(rows[0])
    summary = {
        "schema": "lojban-proof.const-def-slice.v0",
        "profile": PROFILE,
        "target": "Function.const_def",
        "experimental_only": True,
        "lojban_conversion": CONVERSION,
        "lojban_source": SOURCE,
        "lojban_sha256": sha(SOURCE_PATH),
        "peg_parse": peg_result,
        "term_sha256": sha(term_path),
        "lean_version": version,
        "packages": packages,
        "source_sha256": {
            "ConstDefSlice.lean": sha(HERE / "ConstDefSlice.lean"),
            "run_const_def_slice.py": sha(HERE / "run_const_def_slice.py")},
        "raw_sha256": sha(raw),
        "rows": rows,
        "fixed_theorem_denominator": 17,
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n",
                                      encoding="utf-8")
    print("const_def experimental slice:", rows[0]["status"],
          "exact_ir_match=" + str(rows[0]["ir_exact_match"]),
          "Lojban conversion:", CONVERSION)


if __name__ == "__main__":
    args = sys.argv[1:]
    peg = None
    if args and args[0] == "--peg":
        require(len(args) >= 2, "missing --peg path")
        peg = Path(args[1]).resolve()
        args = args[2:]
    if len(args) != 2:
        raise SystemExit("usage: run_const_def_slice.py [--peg PEG_CHECKOUT] "
                         "MATHLIB_CHECKOUT NEW_OUTPUT_DIRECTORY")
    run(Path(args[0]).resolve(), Path(args[1]).resolve(), peg)
