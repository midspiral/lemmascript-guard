# DESIGN_RUNTIME_CONTRACTS.md — verified premises as a runtime boundary

**Status:** implemented; npm release candidate for `lemmascript-guard` 0.1.0

**Updated:** 2026-08-23

## Problem

A LemmaScript proof of a function with preconditions has the shape:

```text
requires₀(args) ∧ … ∧ requiresₙ(args)
    ⇒ implementation(args) satisfies its ensures
```

The theorem says nothing about a call outside that domain. TypeScript types can
describe the shape of `args`, but they do not enforce semantic premises such as
freshness, conservation invariants, relational lengths, call limits, or
remaining budget.

A shell can restate each premise manually before calling the verified core, but
that creates a second contract that can drift. The design goal is one source:
the `//@ requires` clauses already reviewed and proved.

## Generated boundary

For each exported function in LemmaScript's extracted verified surface, the
generator emits a sibling wrapper:

```text
source:  domain.ts
output:  domain.guarded.ts
```

The wrapper evaluates the source clauses in order. On the first failure it
throws `PreconditionError`; if every clause holds it delegates exactly once to
the original implementation.

```text
untrusted well-typed call
        │
        ▼
checks_fn(args) ── false ──→ PreconditionError
        │ true
        ▼
__core.fn(args)
```

Internal core-to-core calls remain raw. The proof already reasons about those
compositions. The guard protects the externally importable authority boundary.

Runtime code imports callable values from the generated module. Type-only and
other non-operational exports remain imported from the source module; the 0.1
artifact is a drop-in for the extracted callable boundary, not a byte-for-byte
copy of every module export.

## Clause order

Clauses become short-circuiting statements, not an eagerly evaluated array.
This preserves two properties:

1. a later expression is evaluated only after all earlier premises hold; and
2. TypeScript control-flow narrowing from an earlier discriminator remains in
   scope for later clauses and diagnostic expressions.

That matches how a verifier checks a later `requires` while assuming preceding
ones.

Each clause receives a deterministic positional identifier such as `admit#3`.
It remains stable while function name and clause order remain unchanged.
Inserting or reordering clauses intentionally changes later identifiers.

## Violation semantics

Returning a typed default would fabricate a result outside the theorem's
domain. The generated boundary therefore throws:

```ts
class PreconditionError extends Error {
  fn: string
  clause: string
  clauseId: string
  args: unknown[]
  detail: unknown
}
```

`message` contains the function and clause, while `detail` contains evaluated
operands or a quantified witness. `args` and `detail` are non-enumerable so
ordinary error inspection does not print them. They remain directly accessible
debugging material and may contain secrets, money values, tool payloads, or
tokens. They are not a safe external response shape and must be sanitized at
the application boundary.

## Companion previews

The generated `can` namespace projects the same ordered checks to booleans:

```ts
if (can.admit(state, call)) {
  // render expected availability
}
```

`can.*` is never enforcement. The operation checks again because relevant
state can change between preview and execution. The preview also assumes
well-typed TypeScript arguments; structural decoding of unknown bytes belongs
before this boundary.

## Executable contract fragment

A clause is enforceable when every operation and symbol can execute from the
generated module. Version 0.1 lowers:

- number, string, and boolean literals;
- arithmetic, comparisons, boolean operators, implication, and equivalence;
- field access, indexing, conditionals, and array literals;
- calls to same-module exported values through `__core`;
- calls to value imports, preserving aliases and module specifiers;
- `in` through a generated container-membership helper;
- `perm` through generated structural multiset equality; and
- implication-bounded `forall` through a finite witness scan.

Quantifier lowering extracts an upper bound and either an explicit lower bound
or zero for a `nat`. A recovered bound must not mention its own quantified
variable. The scan returns `undefined` when no witness fails, so every integer,
including `-1`, remains a valid falsifying witness.

Unsupported AST forms, unbounded quantifiers, ghost-only predicates,
unexported local predicates, and type-only imports are not guessed or replaced
with `true`.

## Fail-loud incomplete generation

An unreachable clause produces:

```ts
// UNENFORCED functionName#i (...reason...): source clause
```

The generator still writes the artifact for inspection, lists every skipped
clause, and exits nonzero. A failed artifact is not shippable. This is useful
for migration because all missing runtime dependencies are visible at once,
while CI still fails closed.

A source with no exported function in the extracted verified surface is an
empty boundary: generation reports the skip and writes nothing.

## Signature reconstruction

Wrappers use structural references to the source function:

```ts
type P = Parameters<typeof __core.fn>
type R = ReturnType<typeof __core.fn>
```

The Raw IR's `tsParams` retains the grouping that prover-facing flattened
parameters lose. The generator uses it to reconstruct:

- ordinary positional parameters;
- destructured object bindings;
- native default expressions; and
- rest arrays, including a rest parameter after optional parameters.

This avoids naming private source types in generated code. Generic functions
need separate treatment because `Parameters<>` and `ReturnType<>` erase their
type relationship; version 0.1 must reject them rather than claim an exact
drop-in signature.

## Package architecture

The npm package ships compiled ESM and one command:

```text
lemmascript-guard FILE.ts
```

It resolves the installed `lemmascript` peer, executes its compiled `lsc
extract`, and loads the same published spec parser used by LemmaScript. Local
structural TypeScript declarations describe only the Raw IR JSON fields this
package consumes, avoiding imports from another repository's TypeScript source.

For plugin development, `LEMMASCRIPT=/path/to/checkout` selects that checkout's
built `tools/dist` files. Production use has no sibling-checkout or `tsx`
requirement.

The Raw IR does not contain the complete import/export syntax surface in
brownfield mode, so `surface.ts` reads that syntax with ts-morph. It does not
perform type checking or dependency traversal. Its purpose is only to route a
spec identifier to a same-module value, a value import, or an unreachable
symbol.

## Artifact and CI discipline

Generated files are committed so application builds do not need the generator.
CI performs two checks:

1. regenerate and require a successful exit with no unenforceable clauses;
2. require a clean Git diff for committed `*.guarded.ts` files.

Projects with `LemmaScript-files.txt` can opt individual sources into the
packaged sweep with `//@ guarded`.

## Cost model

One guarded call evaluates each reached precondition once and then executes the
core. A preview followed by the operation evaluates the checks twice by design.
Bounded quantifiers have runtime proportional to the recovered range, so
applications remain responsible for choosing operationally reasonable bounds.
Nested pairwise distinctness (`forall i < j: f(i) !== f(j)` or `i !== j ==> f(i) !== f(j)`)
and pairwise disjointness (`forall i, j: f(i) !== g(j)`) over unfiltered ranges
are lowered automatically to `O(N)` / `O(N + M)` `Map`/`Set` checks while
preserving exact JavaScript `!==` semantics (including `NaN`) and smallest-witness
reporting.

## Trust boundary

The guarantee depends on:

- LemmaScript extraction and spec parsing;
- the lowering implemented here;
- JavaScript semantics matching the supported contract fragment;
- well-typed inputs or prior structural decoding;
- purity of runtime predicates referenced by `requires`;
- the original verified implementation;
- application discipline that prevents importing the raw operation at the
  effectful boundary; and
- state custody between checking and acting.

The guard is not a sandbox, serializer, authorization service, proof of an
executor, or distributed transaction protocol.

## Case studies

The initial pilot applied generated guards to pure allocation functions in
[`midspiral/eventab-lemmascript`](https://github.com/midspiral/eventab-lemmascript),
replacing UI hand-mirrors with generated `can.*` checks.

The flagship is
[`midspiral/toolgate-lemmascript`](https://github.com/midspiral/toolgate-lemmascript),
where the generated wrapper is the admission boundary immediately before
effectful agent tools. Its verified transition enforces unique call IDs,
per-tool limits, and total budget; the dispatcher commits admitted state before
the first `await` and maps guard failures to safe rejections.

The package's own suite covers CLI failures, ordered clauses, runtime predicate
routing, destructured/default/rest signatures, bounded quantifiers, `in`,
`perm`, generated typechecking, and a fresh tarball installation. ToolGate adds
adversarial stateful integration tests over the flagship boundary.
