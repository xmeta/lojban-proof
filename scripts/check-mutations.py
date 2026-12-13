"""Compile isolated M0 checker mutants and require a differential witness."""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTANTS = {
    "arena-id-equality": ("self.canonical[a] == self.canonical[b]", "a == b", "valid"),
    "ignore-binder-type": ("if !self.equal(t.ty, self.context[pos]) {",
                           "if false && !self.equal(t.ty, self.context[pos]) {", "binder"),
    "oldest-first": ("self.context[pos]", "self.context[self.context.len()-1-pos]", "valid"),
    "ignore-domain": ("!self.equal(domain, self.terms[a].ty) || ", "", "domain"),
    "ignore-result": (" || !self.equal(codomain, t.ty)", "", "result"),
}


def run(directory, source, name, expected=None):
    lib = directory / "liblojban_proof.rlib"
    (directory / "src/lib.rs").write_text(source, encoding="utf8")
    subprocess.run(["rustc", "--edition=2021", "--crate-name=lojban_proof",
                    "--crate-type=rlib", "-Awarnings", "src/lib.rs", "-o", lib],
                   cwd=directory, check=True, timeout=60)
    exe = directory / "reference.exe"
    subprocess.run(["rustc", "--edition=2021", "--test", ROOT / "tests/reference.rs",
                    "--extern", f"lojban_proof={lib}", "-o", exe],
                   cwd=directory, check=True, timeout=60)
    result = subprocess.run([exe, "--exact", "generated_shared_applications"],
                            cwd=directory, capture_output=True, timeout=60)
    log = (result.stdout + result.stderr).decode("utf8", errors="replace")
    if expected is None:
        if result.returncode or "1 passed" not in log:
            raise RuntimeError(log)
        print("baseline: 192 accepted and 768 rejected")
        return
    marker = f"DIFFERENTIAL_MISMATCH fault={expected} "
    if result.returncode != 101 or marker not in log or "1 failed" not in log:
        raise RuntimeError(f"{name}: no expected witness\n{log}")
    print(name, next(line.split("DIFFERENTIAL_MISMATCH ")[1]
                     for line in log.splitlines() if marker in line))


if __name__ == "__main__":
    original = (ROOT / "src/lib.rs").read_text(encoding="utf8")
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        shutil.copytree(ROOT / "src", directory / "src")
        run(directory, original, "baseline")
        for name, (before, after, expected) in MUTANTS.items():
            if original.count(before) != 1:
                raise ValueError(f"{name}: mutation site changed")
            run(directory, original.replace(before, after), name, expected)
