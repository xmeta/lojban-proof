"""Validate the fixed corpus and emit an honest, complete baseline ledger."""
import hashlib
import json
import pathlib
import re
import sys

from fetch_sources import FILES, REV, git_blob

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = HERE / "corpus.json"
NAMES = (
    "AddConstMap", "AddConstMapClass", "AddConstMapClass.semiconj",
    "AddConstMapClass.map_const", "AddConstMapClass.map_const_add",
    "AddConstMapClass.map_add_nsmul", "AddConstMapClass.map_sub_const",
    "AddConstMapClass.map_add_zsmul", "Function.eval_apply",
    "Function.const_def", "Function.const_injective", "Function.onFun_apply",
    "Nat.succ_injective", "Nat.pow_left_injective", "Nat.set_induction",
    "inv_mul_cancel", "mul_inv_cancel", "inv_mul_cancel_left", "mul_div_cancel_right",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load():
    data = json.loads(MANIFEST.read_text(encoding="utf-8"))
    require(data["schema"] == "lojban-proof.mathlib-corpus.v1", "schema")
    require(data["mathlib_revision"] == REV, "revision")
    require(data["lean_toolchain"] == "leanprover/lean4:v4.35.0", "toolchain")
    require(data["license"] == "Apache-2.0", "license")
    require(data["success_target"] == 12, "success target")
    modules = data["modules"]
    require([m["module"].replace(".", "/") + ".lean" for m in modules]
            == list(FILES)[:4], "fixed module order")
    rows = [c for m in modules for c in m["candidates"]]
    require(tuple(c["name"] for c in rows) == NAMES, "fixed candidate set/order")
    require(data["theorem_count"] == 17 and data["declaration_count"] == 2, "counts")
    require([c["kind"] for c in rows] == ["structure", "class"] + ["theorem"] * 17,
            "candidate kinds")
    require(all(c["gaps"] and c["line"] > 0 for c in rows), "gaps/source line")
    return data


def verify_file(root, path, sha):
    data = (root / path).read_bytes()
    require(hashlib.sha256(data).hexdigest() == sha, f"SHA-256 mismatch: {path}")
    if FILES[path]:
        require(git_blob(data) == FILES[path], f"Git blob mismatch: {path}")
    return data


def source_baseline(root):
    data = load()
    verify_file(root, "LICENSE", data["license_sha256"])
    verify_file(root, "lean-toolchain", data["toolchain_sha256"])
    results = []
    for module in data["modules"]:
        path = module["module"].replace(".", "/") + ".lean"
        lines = verify_file(root, path, module["sha256"]).decode("utf-8").splitlines()
        require("Apache 2.0" in "\n".join(lines[:5]), f"license header: {path}")
        for c in module["candidates"]:
            local_name = c["name"].rsplit(".", 1)[-1]
            kinds = r"(?:theorem|lemma)" if c["kind"] == "theorem" else c["kind"]
            pattern = r"^(?:protected )?" + kinds + r" " + re.escape(local_name) + r"(?:\s|$)"
            require(c["line"] <= len(lines) and re.match(pattern, lines[c["line"] - 1]),
                    f"source declaration mismatch: {c['name']}")
            results.append({
                "name": c["name"], "kind": c["kind"], "module": module["module"],
                "source_line": c["line"], "source_status": "SOURCE_MATCHED",
                "elaborated_type": "NOT_RUN", "conversion": "NOT_RUN",
                "meaning": "NOT_RUN", "lean": "NOT_RUN", "rust": "NOT_RUN",
                "reason": "Required IR constructors not yet implemented; see inferred gaps.",
                "inferred_gaps": c["gaps"],
                "elapsed_seconds": None, "peak_rss_bytes": None,
                "proof_bytes": None, "lojban_bytes": None,
            })
    return {"schema": "lojban-proof.mathlib-results.v1",
            "manifest_sha256": hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
            "theorem_denominator": 17, "declaration_denominator": 2,
            "results": results}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: corpus.py MATHLIB_SOURCE_DIRECTORY")
    print(json.dumps(source_baseline(pathlib.Path(sys.argv[1])), ensure_ascii=False, indent=2))
