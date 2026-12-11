# Experimental implication-only core (M0, not FLP or Lean)

Types A ::= atom(n) | A -> A. Atom IDs name arbitrary propositions. Terms have explicit type annotations; variables are zero-based de Bruijn indices (0 is the innermost binder). Contexts extend on the right.

Rules:
- Hyp: if index i resolves to A in context G, then G |- hyp(i) : A.
- Intro: if G,A |- body : B, then G |- intro(body) : A -> B.
- Apply: if G |- f : A -> B and G |- a : A, then G |- apply(f,a) : B.

A closed theorem is accepted only if the root checks in an empty context at the declared goal. No axioms, arbitrary constants, holes, unsafe rules or classical principles. Structural equality of finite types is implemented by bottom-up interning; input arenas must reference earlier nodes. Proof sharing is rechecked under each actual binder context. Limits are not falsity. Unused nodes are shape-validated but not claimed proved. The implementation is a prototype, not a mechanically verified kernel.

## FLP-0 design proposal (#2)
- Preserve the accepted-language subset of the existing PEG grammar.
- Reference upstream observed main 43f60919872aa704b4def08ad6fba74c49c4a6c0; actual dependency and license verification are #4.
- Require full consumption, intact AST and absence of parser limits; map source spans to typed IR. Reject unknown words, implicit bindings, unsupported grammar, edits/erasures and ambiguous semantics.
- Do not equate classical ganai with constructive implication. Select a dedicated controlled construction after parsing positive and negative examples. Explicit declarations, proposition names and proof commands need a specification before implementation.
- Lean reference backend generates only from typed structured IR, tracks axioms, rejects holes and distinguishes limits. Pin Lean version and compare exact formal statements and proofs.
- This document does not freeze a surface syntax. No Lojban source is accepted yet; #2/#4/#5 remain open.
