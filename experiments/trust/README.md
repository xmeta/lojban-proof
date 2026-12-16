# Named trust reports (experimental LPTRUST1)

Run at the repository root with Python 3.10+ and the default Cargo target
directory. Rebuild the trusted local checker from the same checkout before
use. Use a binary-safe shell for redirection (examples use Bash).

```sh
cargo build --locked --offline --example trust_check
python3 -B experiments/trust/report.py experiments/trust/demo.lp > target/report.json
python3 -B experiments/trust/report.py experiments/trust/demo.lp --check target/report.json
python3 -B -m unittest discover -s experiments/trust
```

The demo theorem thm uses lemma. Its direct references are A and lemma.
Its assumptions are parameter A and axiom a. The closed identity theorem
uses only local binders. To identify dependents of a changed ID, select
that ID and rows containing it in transitive in the original report.
Recheck the new environment before using any updated result.

## Input and binding

The first ASCII line is LPTRUST1. Lines end with LF or CRLF. The final
line ending is optional. Blank lines, bare CR and other control characters
are rejected. Use one space between fields. Node
records allocate zero-based node indices in order. Declaration records
allocate a separate ordinal space. All references must point backwards.

- `sort LEVEL`, `var INDEX` (de Bruijn), `global ID`
- `pi DOMAIN BODY`, `lam DOMAIN BODY`, `app FUNCTION ARGUMENT` use node indices.
- `post ID VERSION SOURCE TYPE` and `def ID VERSION SOURCE TYPE VALUE`
  use node indices for TYPE and VALUE. The Rust kernel derives the kind.

IDs are case-sensitive ASCII letters followed by up to 63 letters,
digits, dots, underscores or hyphens. One declaration per ID. SOURCE is
1–256 printable non-space ASCII characters, never fetched. Numbers are
canonical unsigned decimal u32. Maximum 1 MiB input, 4096 nodes and
4096 declarations, 32 MiB report, plus kernel and audit budgets.

## Reproduction and scope

Python lowers IDs to ordinals and sends the resulting expressions and
declarations to the local Rust helper. The helper calls trust::audit.
Only after successful checking does the CLI emit a report. Check mode
compares the exact compact sorted-key ASCII JSON bytes plus LF with
fresh output. Rows and dependency lists are sorted by ID.

Hashes are lowercase SHA-256 of compact sorted-key JSON arrays beginning
with "LPTRUST1" and the record tag. Leaves append their number, global
appends the referenced declaration hash, and binary nodes append their
two child hashes in order. A declaration appends one object with id,
version, source, type_hash and value_hash (null for postulates). This
binds transitive content independently of ordinals and DAG sharing.
Structural equality does not include beta or delta conversion.

The caller supplies the intended environment, stable names and provenance.
Hashes cannot authenticate authorship or guarantee version monotonicity.
Trust the local executable and Python frontend. Failure or timeout gives
no acceptance. This experiment covers explicit postulates and transparent
definitions in the dependent fragment. It does not extend LPCORE01, check
Lean, or support inductive or opaque definitions.
