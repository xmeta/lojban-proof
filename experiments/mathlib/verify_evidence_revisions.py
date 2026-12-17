"""Verify saved reference IR source hashes against immutable Git revisions.

This checks Git object consistency between saved evidence and recorded source
revisions. It is not authentication of the evidence or independent execution.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

from corpus import HERE, require
from run_closure import decode_row, object_fields

LEDGER = HERE / "evidence-source-revisions.json"
REPO_ROOT = HERE.parent.parent
SCHEMA = "lojban-proof.mathlib-evidence-source-revisions.v1"
SOURCE_FILES = ("PolyIR.lean", "RecheckPolyIR.lean", "ClosureAudit.lean",
                "run_poly_ir.py")


def _sha256(data):
    return hashlib.sha256(data).hexdigest()


def _blob_id(data):
    return hashlib.sha1(b"blob %d\x00" % len(data) + data).hexdigest()


def _hex(value, length):
    return type(value) is str and re.fullmatch(f"[0-9a-f]{{{length}}}", value) is not None


def git_bytes(repo, *args):
    try:
        result = subprocess.run(["git", "-C", str(repo), *args],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                timeout=20, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ValueError("git unavailable") from error
    require(result.returncode == 0, f"git {args[0]} failed")
    return result.stdout


def validate_ledger(ledger):
    object_fields(ledger, ("schema", "entries"), "ledger")
    require(ledger["schema"] == SCHEMA, "ledger schema")
    entries = ledger["entries"]
    require(type(entries) is list and 1 <= len(entries) <= 64, "ledger entries")
    seen = set()
    for entry in entries:
        object_fields(entry, ("evidence", "revision", "tree",
                              "source_directory", "sources"), "ledger entry")
        evidence = entry["evidence"]
        require(type(evidence) is str and evidence.endswith(".json") and
                Path(evidence).name == evidence and "\\" not in evidence and
                evidence != ".json" and "\x00" not in evidence, "evidence file")
        require(evidence not in seen, "duplicate evidence entry")
        seen.add(evidence)
        require((HERE / evidence).is_file(), "evidence file missing")
        require(_hex(entry["revision"], 40), "revision")
        require(_hex(entry["tree"], 40), "tree")
        directory = entry["source_directory"]
        relative = PurePosixPath(directory) if type(directory) is str else None
        require(relative is not None and bool(directory) and
                not relative.is_absolute() and ".." not in relative.parts and
                relative.as_posix() == directory and "\x00" not in directory,
                "source directory")
        sources = entry["sources"]
        require(type(sources) is dict and set(sources) == set(SOURCE_FILES),
                "ledger sources")
        for name in SOURCE_FILES:
            source = sources[name]
            object_fields(source, ("sha256", "git_blob"), "ledger source")
            require(_hex(source["sha256"], 64), f"{name} SHA-256")
            require(_hex(source["git_blob"], 40), f"{name} Git blob")


def verify_entry(entry, repo=REPO_ROOT):
    validate_ledger({"schema": SCHEMA, "entries": [entry]})
    record = decode_row((HERE / entry["evidence"]).read_text(encoding="utf-8"))
    require(type(record) is dict and type(record.get("source_sha256")) is dict,
            "evidence source hashes")
    expected = {name: entry["sources"][name]["sha256"] for name in SOURCE_FILES}
    require(record["source_sha256"] == expected,
            "evidence/ledger source hash mismatch")
    require(git_bytes(repo, "cat-file", "-t", entry["revision"]).decode().strip()
            == "commit", "revision is not a commit")
    tree = git_bytes(repo, "rev-parse", entry["revision"] + "^{tree}").decode().strip()
    require(tree == entry["tree"], "revision tree mismatch")
    for name in SOURCE_FILES:
        spec = f"{entry['revision']}:{entry['source_directory'].rstrip('/')}/{name}"
        data = git_bytes(repo, "cat-file", "blob", spec)
        source = entry["sources"][name]
        require(_sha256(data) == source["sha256"], f"{name} SHA-256 at revision")
        require(_blob_id(data) == source["git_blob"], f"{name} Git blob at revision")
    return {"evidence": entry["evidence"], "revision": entry["revision"],
            "sources": len(SOURCE_FILES)}


def verify(repo=REPO_ROOT, ledger_path=LEDGER):
    ledger = decode_row(ledger_path.read_text(encoding="utf-8"))
    validate_ledger(ledger)
    return {"schema": SCHEMA,
            "verified": [verify_entry(entry, repo) for entry in ledger["entries"]],
            "note": "Git object consistency only; not independent execution"}


if __name__ == "__main__":
    try:
        print(json.dumps(verify(), indent=2))
    except ValueError as error:
        raise SystemExit(f"evidence revision verification failed: {error}")
