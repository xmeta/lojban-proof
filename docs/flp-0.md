# FLP-0 candidate — constructive implication
Status: experimental, not frozen. Refs #2 #4 #5 #11.

## Surface grammar
A single canonical ASCII sentence, one space between tokens, no leading or trailing spaces.
```
formula := "broda" | "brode" | "brodi"
         | "lo du'u" formula "kei cu nibli lo du'u" formula "kei"
```
The three reserved placeholders denote arbitrary propositions named P0, P1, P2 (distinct variable names, no assumption of inequality or non-equivalence). They are implicitly quantified as Prop parameters in the experimental rendering, not ordinary discourse anaphora; no other bindings or declarations are supported. The explicit nibli construction denotes constructive implication in FLP-0 only, not a claim that ordinary Lojban nibli has exactly that semantics. No ganai, classical axioms, omitted terminators, quotations, erasures, tense, extra statements or unknown words. No general Lojban interpretation.

Mapping: atom -> P0/P1/P2; implication -> (A -> B). Parentheses are emitted for every arrow. A successful translation establishes only an elaborated proposition, not a theorem.

## Binding and name resolution

Every theorem explicitly binds the following three parameters at its root.
Their scope is the entire formula, including both sides of nested implications.
A word resolves to exactly one entry regardless of earlier inputs. Distinct
occurrences retain their individual source spans. The profile has no local
rebinding, shadowing, name declarations or pronoun resolution.

| Word | IR | Lean parameter |
| --- | --- | --- |
| broda | Atom(0) | P0 : Prop |
| brode | Atom(1) | P1 : Prop |
| brodi | Atom(2) | P2 : Prop |

For example, `lo du'u broda kei cu nibli lo du'u broda kei` resolves to
`P0 -> P0`. Replacing the final broda with go'i fails the profile even
if the general PEG consumes the sentence. The proof renderer generates
fresh h0, h1, … names by binder depth, in a namespace separate from P0–P2.

## Validation boundary
Upstream xmeta/lojban_peg_rs at bf8760c5fbc25a64a760a59f2cd082e447a7d455. Full byte consumption, no parser limit, no truncated AST, balanced known-rule events with valid source ranges. Nonempty terminal leaves must match the complete canonical source token sequence, including expected selma'o/rule names. A separate bounded deterministic recognizer consumes exactly that leaf sequence. Unsupported grammar is rejected even if the upstream PEG accepts it. No semantic interpretation outside this restricted grammar. Input <= 4096 bytes; formula depth <= 32 (root depth 0, last permitted index 31). PEG limits apply independently and are reached first: the pinned parser accepts at most 9 levels of left-nested and 8 levels of right-nested `nibli`, so the profile depth limit is only reachable from synthetic fixtures. Rule names come from the pinned parser table. Synthetic fixtures supply this trusted ID-to-name mapping directly. Parser resource failure is distinct from syntax and profile rejection.

## Reproduction
The parser is an experimental build input. See [dependency provenance](peg-dependency.md) for the pin and notices. Use an existing authorized upstream checkout at the pinned revision, with no local changes. Run `bash experiments/flp0/run.sh /path/to/lojban_peg_rs`. It builds offline, runs tests and compiles a CLI, then demonstrates an elaborated type. Nothing is copied or vendored into this repository. No Lean proof checker, production integration or mathematical soundness claim yet.

See [the proof bridge](flp0-auto-proof.md) for source maps, proof generation, Rust checking and Lean axiom auditing.

Optional reference smoke check: append `--lean` to the command with Lean 4.35.0 already installed through elan. It checks the generated identity proposition with the explicit term `fun h => h`, audits the resulting theorem's axioms, and requires a type mismatch for the same term at P0 -> P1. This is only a two-case smoke check, not the general backend or a differential corpus.

## Partial CI coverage
The dependency-free profile tests run in GitHub Actions, using synthetic event fixtures, not a real PEG or Lean. The separate FLP integration workflow runs the real parser and Lean on the exact PR head and on main. Full local reproduction uses a clean authorized checkout. Lean commands time out after 120 seconds; timeout and unexpected nonzero exits cannot satisfy the negative check.
