"""Build the static Pages directory from a clean, pinned parser checkout."""
from pathlib import Path
import argparse
import hashlib
import platform
import re
import shutil
import subprocess
import sys

from artifact import PIN, write_manifest

root = Path(__file__).resolve().parents[1]
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("peg", type=Path)
args.add_argument("--output", default="site", help="new directory name under target/ (never overwritten)")
options = args.parse_args()
peg = options.peg.resolve()
if not re.fullmatch(r"site(?:-[a-z0-9]+)*", options.output):
    args.error("output must be site or site-<suffix>")
triple = "wasm32-unknown-unknown"
target = root / "target" / ("browser-" + options.output)
out = root / "target" / options.output


def git(project, *args):
    return subprocess.check_output(["git", "-C", project, *args], text=True).strip()


if git(peg, "rev-parse", "HEAD") != PIN or git(peg, "status", "--porcelain"):
    sys.exit("Expected a clean parser checkout at " + PIN)
source = git(root, "rev-parse", "HEAD")
if git(root, "status", "--porcelain"):
    sys.exit("Expected a clean proof source checkout")
for row in (root / "experiments/flp0/peg.sha256").read_text().splitlines():
    digest, name = row.split()
    if hashlib.sha256((peg / name).read_bytes()).hexdigest() != digest:
        sys.exit("Parser checksum mismatch: " + name)

# Fail closed on an existing directory (even an empty one) or symlink. Never
# erase files, including files from a failed or user-managed previous build.
try:
    out.mkdir(parents=True, exist_ok=False)
except FileExistsError:
    sys.exit("Output already exists; choose a new --output name: " + str(out))
try:
    target.mkdir(parents=True, exist_ok=False)
except FileExistsError:
    sys.exit("Build cache already exists; choose a new --output name: " + str(target))

for project in [root, peg]:
    subprocess.run(["cargo", "build", "--locked", "--offline", "--lib", "--release",
                    "--target", triple, "--target-dir", target], cwd=project, check=True)
libs = target / triple / "release"
rustc = ["rustc", "--edition=2021", "--target", triple, "-Dwarnings", "-Copt-level=s"]
subprocess.run([*rustc, "--crate-type=rlib", "--crate-name=peg_names",
                peg / "src/ast_names.rs", "-o", target / "libpeg_names.rlib"], check=True)
subprocess.run([*rustc, "--crate-type=cdylib", "-Cstrip=symbols", "-Clink-arg=-zstack-size=4194304",
                "--extern", f"peg_names={target / 'libpeg_names.rlib'}",
                "--extern", f"lojban_proof={libs / 'liblojban_proof.rlib'}",
                root / "web/kernel.rs", "-o", out / "proof.wasm"], check=True)
shutil.copyfile(libs / "lojban_peg_rs.wasm", out / "peg.wasm")
shutil.copyfile(root / "editor/document.mjs", out / "document.js")
for name in ["index.html", "style.css", "app.js", "worker.js", "engine.js"]:
    shutil.copyfile(root / "web" / name, out / name)
for source_file, dest in [(root / "LICENSE", "license.txt"), (peg / "LICENSE", "peg-license.txt"),
                     (peg / "THIRD_PARTY_NOTICES.md", "notices.txt")]:
    shutil.copyfile(source_file, out / dest)
(out / ".nojekyll").touch()
if (git(root, "rev-parse", "HEAD") != source or git(root, "status", "--porcelain")
        or git(peg, "rev-parse", "HEAD") != PIN or git(peg, "status", "--porcelain")):
    sys.exit("Source changed during build")
tools = {name: subprocess.check_output(command, text=True).strip() for name, command in
         [("rustc", ["rustc", "-vV"]), ("cargo", ["cargo", "--version"]), ("node", ["node", "--version"])]}
tools.update(python=sys.version, platform=platform.platform(), target=triple)
write_manifest(out, source, tools)
