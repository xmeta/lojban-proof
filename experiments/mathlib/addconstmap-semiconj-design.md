# AddConstMapClass.semiconj: design-only IR and profile prototype

## Scope and status

This directory contains a **design-only** IR/profile prototype for the
mandatory case `AddConstMapClass.semiconj`. It does **not** claim a Lojban
conversion, a lowered surface, or a proof recheck. The machine-readable
artifact records:

- `design_status`: `DESIGN_ONLY_NOT_CONVERSION`
- `lojban_conversion`: `NOT_RUN`
- fixed theorem denominator: `17`
- conversion claim: `false`

The validator checks that the prototype contains the required representation
pieces and fail-closed profile rules. Passing this check means only that the
design artifact is well-formed.

## Required representations

| Lean object | IR representation | Key metadata |
| --- | --- | --- |
| `AddConstMap` | `structure` declaration | level params `uG, uH`; result sort `succ(max(uG,uH))`; 6 parameters; fields `toFun`, `map_add_const'`; constructor `AddConstMap.mk`; projections `AddConstMap.toFun`, `AddConstMap.map_add_const'` |
| `AddConstMapClass` | `class` declaration | level params `uF, uG, uH`; `Prop` result sort `0`; `outParam` parameters `G, H, a, b`; explicit `Add G`, `Add H` and `FunLike` instance binders; field projection `AddConstMapClass.map_add_const` |
| `Add`, `HAdd`, `DFunLike` | `class` declarations | explicit fields/projections `Add.add`, `HAdd.hAdd`, `DFunLike.coe`; `outParam` metadata on `HAdd.gamma`, `DFunLike.alpha`, `DFunLike.beta` |
| `FunLike` | `definition` declaration | reducible alias to `DFunLike`; explicit universes `uF, uG, uH`; used as `FunLike.{succ(uF),succ(uG),succ(uH)}` in the target |
| `instHAdd` | `instance` declaration | explicit dictionary mapping from `Add` to `HAdd`; no instance search |
| `Function.Semiconj` | `definition` declaration | explicit universe `uG, uH`; body `forall x, f (ga x) = gb (f x)`; unfolding only on explicit profile request |
| `Eq`, `Eq.refl` | `builtin` declarations | homogeneous equality with explicit type and universe level |
| `AddConstMapClass.map_add_const` | explicit projection term in the proof body | exact projection spine `F G H instAddG instAddH a b instFunLike instAddConstMap f`; leaves `forall x : G, ...` |

### Target binder order

The target `AddConstMapClass.semiconj` uses this binder order and role list:

1. `F` implicit, `Sort(succ(uF))`
2. `G` implicit, `Sort(succ(uG))`
3. `H` implicit, `Sort(succ(uH))`
4. `instFunLike` instance-implicit, `FunLike.{succ(uF),succ(uG),succ(uH)} F G H`
5. `a` implicit, `G`
6. `b` implicit, `H`
7. `instAddG` instance-implicit, `Add.{uG} G`
8. `instAddH` instance-implicit, `Add.{uH} H`
9. `instAddConstMap` instance-implicit, `AddConstMapClass.{uF,uG,uH} F G H instAddG instAddH a b instFunLike`
10. `f` explicit, `F`

This differs from the declaration parameter order of `AddConstMapClass`
(`F G H AddG AddH a b FunLike`). The profile stores binder order and role
explicitly, so a conversion cannot guess the projection argument spine.

### Equality and proof

The statement is `Function.Semiconj` applied explicitly to:

- `DFunLike.coe` at `f` with explicit dictionary `instFunLike`
- `fun x : G => HAdd.hAdd (instHAdd G instAddG) x a`
- `fun x : H => HAdd.hAdd (instHAdd H instAddH) x b`

The unfolded equality is `Eq` at universe level `succ(uH)` on type `H`:

`f (HAdd.hAdd (instHAdd G instAddG) x a) = HAdd.hAdd (instHAdd H instAddH) (f x) b`

The proof body is exactly the class field projection
`AddConstMapClass.map_add_const` applied to the ten named arguments above,
leaving `forall x : G, ...`. It does not use the target theorem itself and
does not use `Eq.refl` for the semiconj statement. `Eq.refl` is declared for
completeness and future equality leaves.

## Profile v0 design rules

Profile id: `addconstmap-semiconj-profile-v0-design`.

Required surface forms:

- explicit named universe parameters and explicit level arguments using only
  `0`, successor, `max` and `imax`;
- `Type u = Sort(succ(u))` and `Prop = Sort(0)`;
- binder order and binder roles (`implicit`, `explicit`, `instanceImplicit`);
- structure and class declarations with named fields, projections, constructors
  and `outParam` declaration metadata;
- explicit dictionary arguments and explicit projection terms, including full
  argument spines;
- transparent definition declarations with an explicit unfolding policy;
- a built-in `Eq` with explicit type and universe level.

Fail-closed restrictions:

- **No typeclass search**: every dictionary is a named argument and must be
  supplied at each use.
- **No coercion insertion**: `DFunLike.coe`, `Add.add`, `HAdd.hAdd` and
  `instHAdd` must appear explicitly.
- **No `outParam` solving**: `outParam` is declaration metadata only.
- **No universe inference**: every universe parameter and constant universe
  argument is explicit; missing or undeclared levels reject the term.
- **No implicit unfolding**: only `Function.Semiconj` is unfolded for this
  target, and only on explicit profile request.
- **No target theorem reference** in the proof.

## Gaps with existing prototypes

- PolyIR includes explicit universe arguments and instance binder modes,
  natural numbers and successor, and a bounded set of global references
  for semiconjugacy. The separate surface experiment uses pinned Lean
  declarations. It does not reconstruct class or structure definitions,
  projection metadata, recursors or `outParam` semantics from this design.
- FLP-1 surface terms have only `Individual(A/B)` and `Predicate(domains)`
  types; `du` applies to individuals only. There is no universe, Pi, `Sort`,
  structure, class or projection form.
- No Lojban phrase or PEG rule for this profile is implemented here. No
  lowering or roundtrip is claimed.

## Validation

The JSON artifact is checked by `addconstmap_semiconj_ir.py`; negative tests
in `test_addconstmap_semiconj_ir.py` cover conversion claims, universe errors,
missing projections/fields, binder-order changes, projection-spine changes,
unfolding removal and duplicate JSON keys.

Run from the repository root:

```sh
python3 -B experiments/mathlib/addconstmap_semiconj_ir.py
python3 -B -m unittest experiments/mathlib/test_addconstmap_semiconj_ir.py
```

The validator checks selected fixed-profile metadata, including exact result sorts,
constructor, dictionary direction and field links, unfolding policy and ordered
statement argument descriptors. It does not parse or type-check the remaining
free-form type/value descriptors, prove semantic equivalence, or run Lean.
DESIGN_ONLY_NOT_CONVERSION and NOT_RUN remain mandatory.
