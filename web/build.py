"""Build the static Pages directory from a clean, pinned parser checkout."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
peg = Path(sys.argv[1]).resolve()
pin = "bf8760c5fbc25a64a760a59f2cd082e447a7d455"
triple = "wasm32-unknown-unknown"
target = root / "target" / "browser"
out = root / "target" / "site"
out.mkdir(parents=True, exist_ok=True)


def git(*args):
    return subprocess.check_output(["git", "-C", peg, *args], text=True).strip()


if git("rev-parse", "HEAD") != pin or git("status", "--porcelain"):
    sys.exit("Expected a clean parser checkout at " + pin)
for row in (root / "experiments/flp0/peg.sha256").read_text().splitlines():
    digest, name = row.split()
    if hashlib.sha256((peg / name).read_bytes()).hexdigest() != digest:
        sys.exit("Parser checksum mismatch: " + name)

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
for source, dest in [(root / "LICENSE", "license.txt"), (peg / "LICENSE", "peg-license.txt"),
                     (peg / "THIRD_PARTY_NOTICES.md", "notices.txt")]:
    shutil.copyfile(source, out / dest)
(out / ".nojekyll").touch()
