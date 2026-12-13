"""Compile isolated checker mutants and require a failing regression test.

M0 mutants must produce a differential witness against tests/reference.rs.
Dependent kernel and search mutants must fail one named regression test.
"""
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
# name: (source file, original text, mutated text, test binary, exact test)
RULE_MUTANTS = {
    "dependent-skip-domain-conversion": (
        "src/dependent.rs", "                self.equal(a, c, depth + 1)?;\n", "",
        "dependent", "rules_check_domains"),
    "dependent-skip-lambda-domain": (
        "src/dependent.rs",
        "                self.sort(a, depth + 1)?;\n                self.locals.push(a);\n"
        "                let result",
        "                self.locals.push(a);\n                let result",
        "dependent", "rules_check_domains"),
    "dependent-skip-pi-domain": (
        "src/dependent.rs", "let i = self.sort(a, depth + 1)?;",
        "let i = self.sort(a, depth + 1).unwrap_or(0);",
        "dependent", "rules_check_domains"),
    "search-no-deepening": (
        "src/search.rs", "for bound in 1..=MAX_SEARCH_DEPTH {",
        "for bound in MAX_SEARCH_DEPTH..=MAX_SEARCH_DEPTH {",
        "unit", "search::tests::shallow_proof_behind_looping_head"),
    "search-cut-as-absence": (
        "src/search.rs", "Ok(None) if !search.cut => Round::Absent",
        "Ok(None) => Round::Absent",
        "unit", "search::tests::depth_cut_is_limit_not_absence"),
    "search-no-full-depth-round": (
        "src/search.rs", "round(&canonical, goal, MAX_SEARCH_DEPTH, MAX_SEARCH_WORK, true)",
        "round(&canonical, goal, 0, MAX_SEARCH_WORK, true)",
        "unit", "search::tests::full_depth_round_keeps_depth_first_proofs"),
    "search-assumption-before-cut": (
        "src/search.rs", "if self.plain && depth >= self.bound {",
        "if false && depth >= self.bound {",
        "unit", "search::tests::full_depth_round_matches_plain_depth_first_search"),
    "search-keep-proved-cut": (
        "src/search.rs", "self.cut = cut_before;", "",
        "unit", "search::tests::proved_subgoal_forgets_its_depth_cut"),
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


def run_rule(directory, path, source, name, binary, test, mutated):
    (directory / path).write_text(source, encoding="utf8")
    exe = directory / f"{binary}.exe"
    if binary == "unit":
        command = ["rustc", "--edition=2021", "--test", "--crate-name=lojban_proof",
                   "-Awarnings", "src/lib.rs", "-o", exe]
    else:
        lib = directory / "liblojban_proof.rlib"
        subprocess.run(["rustc", "--edition=2021", "--crate-name=lojban_proof",
                        "--crate-type=rlib", "-Awarnings", "src/lib.rs", "-o", lib],
                       cwd=directory, check=True, timeout=60)
        command = ["rustc", "--edition=2021", "--test", ROOT / f"tests/{binary}.rs",
                   "--extern", f"lojban_proof={lib}", "-o", exe]
    subprocess.run(command, cwd=directory, check=True, timeout=120)
    result = subprocess.run([exe, "--exact", test], cwd=directory,
                            capture_output=True, timeout=60)
    log = (result.stdout + result.stderr).decode("utf8", errors="replace")
    if not mutated:
        if result.returncode or "1 passed" not in log:
            raise RuntimeError(f"{name}: baseline failed\n{log}")
    elif result.returncode != 101 or "1 failed" not in log:
        raise RuntimeError(f"{name}: mutant survived {test}\n{log}")
    print(name, "baseline passes" if not mutated else "killed", test)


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
        originals = {path: (ROOT / path).read_text(encoding="utf8")
                     for path, *_ in RULE_MUTANTS.values()}
        (directory / "src/lib.rs").write_text(original, encoding="utf8")
        checked = set()
        for name, (path, before, after, binary, test) in RULE_MUTANTS.items():
            source = originals[path]
            if source.count(before) != 1:
                raise ValueError(f"{name}: mutation site changed")
            if (binary, test) not in checked:
                run_rule(directory, path, source, name, binary, test, False)
                checked.add((binary, test))
            run_rule(directory, path, source.replace(before, after), name,
                     binary, test, True)
            (directory / path).write_text(source, encoding="utf8")
