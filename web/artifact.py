"""Strict, byte-for-byte browser artifact verification (no deployment rights)."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import stat

PIN = "bf8760c5fbc25a64a760a59f2cd082e447a7d455"
FILES = frozenset({".nojekyll", "proof.wasm", "peg.wasm", "document.js",
                   "index.html", "style.css", "app.js", "worker.js", "engine.js",
                   "license.txt", "peg-license.txt", "notices.txt"})
MANIFEST = "manifest.json"
NOTICE_HASHES = {
    "peg-license.txt": "215b4b4fbc565e1f60ab633ebd336ac7be897c65f741cd900a6af7bf6ca85a2c",
    "notices.txt": "51be36d5a2d34a5c32fff62bc422d672948dbce832bc21e5584214e46651ad03",
}
TOOLS = {"rustc", "cargo", "node", "python", "platform", "target"}


def digest(path):
    with path.open("rb") as handle:
        h = hashlib.sha256()
        for chunk in iter(lambda: handle.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def inventory(directory, expected):
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("artifact is not a real directory")
    actual = {p.name for p in directory.iterdir()}
    if actual != expected:
        raise ValueError(f"artifact allowlist mismatch: missing={sorted(expected-actual)}, extra={sorted(actual-expected)}")
    for name in actual:
        if not stat.S_ISREG((directory / name).lstat().st_mode):
            raise ValueError(f"non-regular artifact: {name}")


def write_manifest(directory, source, tools):
    inventory(directory, FILES)
    manifest = {"schema": 1, "source_revision": source, "peg_revision": PIN,
                "tools": tools, "sha256": {n: digest(directory / n) for n in sorted(FILES)}}
    (directory / MANIFEST).write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    return verify(directory, source)


def verify(directory, source=None):
    inventory(directory, FILES | {MANIFEST})
    manifest = json.loads((directory / MANIFEST).read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or set(manifest) != {"schema", "source_revision", "peg_revision", "tools", "sha256"}:
        raise ValueError("invalid manifest schema")
    if (manifest["schema"] != 1 or manifest["peg_revision"] != PIN
            or not isinstance(manifest["source_revision"], str)
            or not re.fullmatch(r"[0-9a-f]{40}", manifest["source_revision"])
            or (source is not None and source != manifest["source_revision"])):
        raise ValueError("revision mismatch")
    tools = manifest["tools"]
    if (not isinstance(tools, dict) or set(tools) != TOOLS
            or not all(isinstance(v, str) and v for v in tools.values())
            or tools["target"] != "wasm32-unknown-unknown"):
        raise ValueError("invalid toolchain metadata")
    hashes = manifest["sha256"]
    if not isinstance(hashes, dict) or set(hashes) != FILES:
        raise ValueError("invalid hash allowlist")
    for name in FILES:
        if hashes[name] != digest(directory / name):
            raise ValueError(f"SHA-256 mismatch: {name}")
    for name, expected in NOTICE_HASHES.items():
        if hashes[name] != expected:
            raise ValueError(f"pinned PEG notice mismatch: {name}")
    return manifest


def compare(trusted, candidate, source=None):
    verify(trusted, source)
    verify(candidate, source)
    # A self-consistent candidate manifest is not proof of provenance.
    for name in FILES | {MANIFEST}:
        if digest(trusted / name) != digest(candidate / name):
            raise ValueError(f"differs from trusted build: {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--source", required=True)
    parser.add_argument("--against", type=Path, help="candidate directory; first directory must be trusted")
    args = parser.parse_args()
    if args.against is None:
        verify(args.directory, args.source)
    else:
        compare(args.directory, args.against, args.source)
    print("ARTIFACT_VERIFIED", args.source)
