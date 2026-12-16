# Structural folds over Nat and List Nat (#46)

This experiment checks first-order equations and returns bounded natural
numbers. It uses the constructor checker and case selection from
[inductive signatures](inductive.md). It adds no definitional equality,
delta rule, global theorem or general recursion to the proof kernel.
Successful evaluation is not a proof certificate.

## Input and typing

Fold::check takes a family and two nonempty straight-line branches.
The first input is the structural argument. A fixed natural parameter
is shared by all calls. The base branch handles zero or nil. The step
branch handles successor or cons. Operation indices refer to earlier
registers of the same branch. Both branches are checked in full and the
last register must be scalar.

Literal, Parameter, Add and Mul are scalar. Scrutinee is the current
input. Field(0) of successor is its predecessor. Cons has scalar head
Field(0) and list tail Field(1). A list may only flow through aliases
or into a structural call. There is no syntax for arbitrary functions,
nested matching, mutual definitions or changing the fixed parameter.

## Why execution terminates

Only a predecessor or tail has direct-child provenance. Alias copies
that fact. Arithmetic and recursive results lose it. Even adding zero
to the predecessor cannot justify a call. Recur must consume a register
with that provenance and compiles to a read of the induction hypothesis.
No dynamic call target survives compilation.

The evaluator represents n by n successors of zero and a list by cons
cells built from the end. The checked DAG contains one node per suffix
or natural, with the base at index zero. Each child has a smaller index.
The evaluator visits each node once in ascending order. In the step
case it reads the previously computed result for the unique child.
Multiple uses share that result. These are strict equations, so even
an unused arithmetic operation can hit a limit.

## Limits and tests

At most 4096 operations per branch and 4096 input nodes including the
base. The sum of executed branch lengths must not exceed 100000.
Checked u64 overflow and budget exhaustion return Limit. Invalid data
flow returns Malformed and a well-indexed but unjustified call returns
NonStructural. All are separate from successful values.

Run `cargo test --locked --test structural`. The pinned Lean comparison
in `scripts/check-dependent.sh` checks 48 results against arithmetic,
factorial, length and a noncommutative right fold. It compares concrete
answers only. Proof-kernel reduction remains open.

## List-valued map

ListMap::check accepts a scalar head expression with only Field(0),
the fixed parameter, constants, aliases, addition and multiplication.
Even dead references to the list, tail or recursive result are rejected.
The surrounding recursion is fixed: nil maps to nil and cons x xs maps
to cons (head x) (map xs). Internally the evaluator stores one mapped
head per nonempty suffix. Reversing this buffer and dropping the empty
suffix marker implements cons without quadratic copying. The same node,
operation and arithmetic limits apply. Five Lean examples compare this
path with List.map, including the empty list and repeated values.
