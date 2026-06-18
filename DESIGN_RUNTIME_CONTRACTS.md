# DESIGN_RUNTIME_CONTRACTS.md — a drop-in protected core

**Status:** implemented — `lemmascript-guard` plugin (`lsguard`, `check-guarded.sh`)
**Date:** 2026-06-13
**Trigger:** every shipped study pairs a verified core with an untrusted shell
that may only call the proven ops in-contract. Today the shell re-states each
`//@ requires` by hand (eventab's `hasItems`/`fullyPaid`, `ui/src/App.tsx`),
with nothing tying the guard to the clause it mirrors — so it drifts. Running
example, modified on the fly:
[`midspiral/eventab-lemmascript`](https://github.com/midspiral/eventab-lemmascript/).

## The idea

A precondition is a predicate over a function's inputs only. lsc already parses
`//@ requires` into `Expr[]` (`tools/src/ir.ts:93`) and lowers it to Dafny.
Lower it once more, to executable TS, and emit a **drop-in module** with the
*same exports and signatures* as the core:

```ts
import { bill, balances, settleRounded } from "../../src/allocate.guarded";
```

Each guarded function checks its own `requires`, then delegates to the verified
impl. The client swaps one import and **deletes every hand-guard** — the core
defends its contract, the caller never re-states it.

## On violation: throw

Out-of-contract is a bug — the proof promises nothing there, so returning a
typed default would fabricate an answer. Throwing is the only honest semantics
that keeps return types identical (a true drop-in). The error always **carries the full structured cause** as fields:

```ts
class PreconditionError extends Error {
  fn: string; clause: string; clauseId: string;
  args: unknown[];   // raw inputs — to reproduce
  detail: unknown;   // the failing clause's evaluated operands; a forall → the falsifying witness
}
```

`detail` is the debugging payload the AST lets us capture: each operand's actual
value — `{ "sumTo(paid)": 4224, "sumTo(owed)": 4220 }`, or for
`forall(k, weights[k] >= 0)` the witness `{ k: 3, value: -2 }` — so you see
*why* it broke, not just the inputs. Call site comes free from `extends Error`
(`.stack`). `message` stays the safe summary `precondition failed in {fn}:
{clause}` — values live on the fields, not the string (they'd leak money/tokens
into casual logs). `clauseId` is a stable id so dashboards key on it, not phrasing.

## What's generatable

A clause is emittable iff every symbol it names is **runtime-reachable from the
drop-in**: a comparison or arithmetic op, `.length`, `in` membership (via
`__inOp`), the `perm` spec builtin (via `perm`, a counting multiset-equality over a
structural `__eq` — mirroring the resolver's `multiset(a)==multiset(b)`), a bounded
`forall` (a witness scan), or a predicate call routed by where it is defined — a
same-module export through `__core`, or an import from another module re-imported by name. Anything else is unreachable: a ghost
predicate that lives only in the `.dfy`/`.lean` translation, a real function left
unexported or never imported into the verified file, or a quantifier with no
recoverable bound.

The unit skipped is the **clause**, not the function: the drop-in always
re-exports every function, so an unreachable clause is replaced by a
`// UNENFORCED` marker — never a silent `true` (which would launder unchecked as
checked) — while the function's reachable clauses are still checked. But an incomplete guard that
*looks* complete is the one thing worse than no guard, so the generator **barks**:
a loud, itemized report of every unenforceable clause and a **non-zero exit**, so
it fails a build rather than passing quietly. The only way to ship is to make the
predicate TS-expressible or drop the `//@ requires` the guard can't keep.

**Eventab has zero such clauses** — every `requires` is comparisons, `.length`,
bounded `forall`, and `sumTo` — so its guarded core is *complete*. That is why
it's the pilot, ahead of the graph-shaped studies that will hit ghost
predicates.

## Companion predicate (for expected states)

A UI distinguishes *expected* not-yet-valid states (tab not fully paid →
render a prompt) from *unexpected* bugs (wrong array wired). Throwing fits the
bug, not the prompt. So the same generator also emits, **under a `can`
namespace**, a boolean predicate per function — called *only to decide what to
render*, never to re-derive the contract. The top-level exports stay the
pristine drop-in (the core's exact names); the predicates live beside them:

```ts
import { balances, can } from "../../src/allocate.guarded";
if (can.balances(paidV, totals)) { bal = balances(paidV, totals); /* … */ }
```

`can.balances(...)` returns `boolean`, projected from the same per-clause checks
the guard runs — no extra logic, so it's always emitted. eventab's
`hasItems`/`fullyPaid` become `can.bill(...)` / `can.balances(...)`.

## eventab, before → after

```ts
// one-line swap — every call below is now contract-protected:
import { itemShare, bill, balances, settleRounded } from "../../src/allocate.guarded";
```

The shell's hand-guards (`hasItems`, `fullyPaid`) stop being load-bearing for
correctness: the core enforces, so one that ever drifts from its clause throws
loudly instead of silently computing a wrong number. `bill` now also checks
`sumTo(itemVectors[i], n) === prices[i]` — the `itemShare → bill` composition
glue the shell never checked and no per-function proof covers. The prose
contract block and the precondition field-comments on `Result` delete; where a
check still drives *rendering* (the not-fully-paid screen), back it with the
companion predicate above so it stays faithful, not a hand-mirror.

## Implementation

`lemmascript-guard` is a separate project — a LemmaScript plugin checked out beside
`LemmaScript` and the verified cores. It consumes LemmaScript's public frontend and adds
nothing *guard-specific* to it: `lsguard FILE` (`src/guard.ts`) gets the Raw IR from the
sibling's public `lsc extract` and imports the pure `parseExpr` + IR types. Routing a
predicate symbol also needs the module's import/export surface, which the Raw IR omits — in
brownfield mode (a file with any `//@ verify`) `extract` keeps only the verified slice,
dropping imports and unverified helper exports — so the emitter reads that surface from the
source with ts-morph (`src/surface.ts`). The emitter (`guard-command.ts`) re-parses each
`//@ requires` string into a `RawExpr` and lowers it to executable TS (near 1:1, with
`==>`/`<==>` rewrites, `in` → the `__inOp` helper, `perm` → the `perm` multiset-equality helper
(`perm` is an ambient `GLOBALS` name backing it), and `forall` → a witness scan over the
`lo<=v && v<hi` range; non-TS-resident clauses marked `// UNENFORCED` and barked, exit 1).
A function's clauses are lowered **in
order** as short-circuiting checks — each is evaluated only once the earlier ones hold, and
evaluation stops at the first failure (the same clause the guard throws on). This is the
faithful runtime reading of a precondition conjunction, and it is the order Dafny already
uses, checking each `requires` assuming the earlier ones. So a later clause may both *depend
on* an earlier one at runtime (a field access well-defined only once a union's discriminant
is fixed) and be *type-narrowed* by it under TypeScript's control-flow analysis (the
discriminated-union arm an earlier clause establishes is visible to later clauses and their
`detail` closures). Working pre-transform keeps the original names. It wraps only the **exported boundary** — read from a generic `exported` flag the
Raw IR now carries (`extract` via `getExportedDeclarations()`); core → core calls stay raw,
and unexported helpers aren't importable anyway (a file with no exported functions emits
nothing). Each wrapper's signature is taken from the core itself —
`(...args: Parameters<typeof __core.fn>): ReturnType<typeof __core.fn>` — so the drop-in
never names or imports a core type, even a module-private one used in an exported signature.
The inner `checks_` reconstructs each clause's variables from those `args` using the
original-signature grouping the Raw IR carries (`tsParams`) — the prover-facing flat `params`
having dropped it: a destructured object param is read field-by-field (`args[i].field`), a
rest param sliced (`args.slice(i)`), and a parameter default mirrored as a native `checks_`
default so JS applies it exactly as the core does. Types stay structural here too (`__P[i]`,
indexed access, `NonNullable<…>`, an `infer`red rest), naming no core type.
It is emitted to pass strict tsconfigs (erasable-only syntax — explicit fields, no parameter
properties; `_`-prefixed unreferenced `checks_` params for `noUnusedParameters`; an
`/* eslint-disable */` header), typechecked against the core, **committed** (so consumers
import it with no build step), regenerated, never hand-edited.

**Opt-in & CI.** A source file carries `//@ guarded` to mark it for the sweep (a marker
only — it doesn't gate generation). Run from a project, `check-guarded.sh` regenerates the
drop-ins of the `//@ guarded` subset of its `LemmaScript-files.txt`. The drift gate matches
`.dfy.gen`: the project's CI regenerates, then `git diff --exit-code -- '*.guarded.ts'`
confirms the committed file matched the source.

**Cost.** The guard re-evaluates the precondition once — same complexity class as the
function, a constant factor (≈1.0–1.5× in eventab, → 1.0 as the body dominates): tens–
hundreds of ns per call at UI sizes, negligible.

Shipped on eventab: `src/allocate.guarded.ts` (13 functions), typechecks, 12 core +
10 browser checks green.

Second study — **clear-split** (`src/logic/logic.guarded.ts`, 6 functions): a verified
*reducer* rather than eventab's pure allocators. `step` is guarded by `inv(model)` (an
in-module call to the exported invariant) and `computeBalance` by six relational length
bounds. The frontend change is a **single one-line import swap** to the drop-in — the
original control flow is untouched — so the runtime enforcement comes purely from the swap.
Browser-verified end-to-end (conservation holds; no console errors) and an out-of-contract
call throws `PreconditionError` (`computeBalance` length mismatch, `step` on a non-`inv`
model). It is what surfaced the three generalizations above — eventab masked them by
exporting every function and using only primitive types. As with eventab, the integration
stays local while the generator is private.

## Coverage

A drop-in generates for all 52 verified cores across the 22 README studies. Where a study has
a local typecheck gate, every generated file compiles clean — zero type errors, down from 28
before predicate routing (22 from cross-module predicates, 6 from ghosts). The generalizations
that got there: exported-boundary wrapping, structural `Parameters<>`/`ReturnType<>`
signatures, ordered short-circuit clauses (which also give union narrowing), signature
reconstruction from `tsParams` (destructured, rest, and default params), hoisting
`arr[loopVar]` to a loop-body `const` so forall clauses can narrow it, and reading the
import/export surface so a predicate from another module is checked through a named import
while a truly unreachable one skips and barks.

Two shapes carry no full contract:
- **Empty guard** — brownfield in-place verification of non-exported helpers; nothing to wrap.
- **Partial guard** — a clause names a symbol the drop-in cannot reach: a ghost predicate in
  the `.dfy`/`.lean` translation, a real function left unexported or never imported into the
  verified file, or a quantifier with no recoverable bound. The reachable clauses are still
  enforced; the unreachable one is marked `// UNENFORCED` and the generator barks (non-zero
  exit) — a loud, acknowledged state, never silent. This is the genuine limit, now made
  un-ignorable.
