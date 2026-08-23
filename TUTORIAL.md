# From a proved precondition to a runtime boundary

LemmaScript proves conditional theorems. If a function requires a valid state
and sufficient quota, the proof establishes what happens only under those
conditions. TypeScript's type system cannot require that `remaining >= cost` at
every call site.

This tutorial turns those proof premises into the only runtime entrance to the
operation.

## 1. Write and verify the core

Create `src/quota.ts`:

```ts
export interface Quota {
  remaining: number
}

export function valid(q: Quota): boolean {
  return q.remaining >= 0
}

export function admit(q: Quota, cost: number): Quota {
  //@ requires valid(q)
  //@ requires cost > 0
  //@ requires cost <= q.remaining
  //@ ensures valid(\result)
  //@ ensures \result.remaining === q.remaining - cost
  return { remaining: q.remaining - cost }
}
```

The proof of `admit` may assume three facts:

1. the incoming state is valid;
2. cost is positive; and
3. cost fits in the remaining quota.

That proof does not protect a raw JavaScript caller by itself. Calling
`admit({ remaining: 2 }, 9)` is still possible unless the runtime boundary
checks the premises.

## 2. Install and generate

```sh
npm install --save-dev lemmascript lemmascript-guard
npx lemmascript-guard src/quota.ts
```

The command writes `src/quota.guarded.ts`. Commit that generated file alongside
the core.

Conceptually, its operational path is:

```text
admit(args)
  → evaluate valid(q)
  → evaluate cost > 0
  → evaluate cost <= q.remaining
  → call the original admit exactly once
```

The generated code contains one shared check table. Both enforcement and
`can.admit` consume that table; there is no handwritten mirror.

## 3. Put the generated module at the boundary

Import TypeScript-only declarations from the source and callable values from
the guard:

```ts
import type { Quota } from "./quota.js"
import { admit, can, PreconditionError } from "./quota.guarded.js"

let quota: Quota = { remaining: 5 }

if (can.admit(quota, 3)) {
  quota = admit(quota, 3)
}
```

`can.admit` is appropriate for expected availability—for example, disabling a
button whose cost no longer fits. It never grants authority. The subsequent
`admit` call checks the clauses again because state may have changed between
rendering and execution.

For unexpected violations, catch the generated error at the boundary:

```ts
try {
  quota = admit(quota, 9)
} catch (error) {
  if (error instanceof PreconditionError) {
    console.log(error.clauseId) // admit#2
  } else {
    throw error
  }
}
```

The fields `args` and `detail` are non-enumerable diagnostic data and may
contain sensitive application values. They remain directly accessible; map
them to an application-safe rejection rather than logging or returning them.

## 4. Understand clause identity and order

Each clause receives a deterministic positional ID:

```text
admit#0  valid(q)
admit#1  cost > 0
admit#2  cost <= q.remaining
```

Checks run in that order and stop on failure. This matters when a later clause
is safe only after an earlier discriminator or bounds check has succeeded.

The IDs are stable while clause order is unchanged. Adding or moving a clause
renumbers later IDs, so treat an intentional change as an observable contract
change and review affected tests or dashboards.

## 5. Let incomplete generation fail the build

Suppose a precondition names a predicate that exists only in a Dafny proof
addition:

```ts
//@ requires ghostPolicyAllows(q, cost)
```

The generated TypeScript cannot call that predicate. Instead of pretending the
clause is true, `lemmascript-guard` writes an `UNENFORCED` marker, reports the
specific symbol, and exits nonzero. The remedy is to make the predicate an
executable exported/imported TypeScript helper or to remove the runtime claim.

For a single file, use this CI gate:

```sh
npx lemmascript-guard src/quota.ts
git diff --exit-code -- src/quota.guarded.ts
```

For several guarded LemmaScript cores, place `//@ guarded` in each source and
use the existing `LemmaScript-files.txt`:

```sh
./node_modules/lemmascript-guard/check-guarded.sh
git diff --exit-code -- '*.guarded.ts'
```

The first command proves every selected precondition was executable. The diff
gate proves the reviewed, committed artifact is exactly what current source
contracts generate.

## 6. Keep the trust boundary honest

The generated checks assume arguments already have their declared TypeScript
shapes. If a call originates as JSON, decode and structurally validate it first.
The guard then enforces relational facts such as freshness, bounds, invariants,
and budgets that ordinary structural validators do not express.

Also ensure:

- runtime code cannot bypass the generated import and reach the raw operation;
- helper predicates used by `requires` are pure;
- state ownership prevents another path from racing or replacing checked state;
- effects happen only after successful guarded admission; and
- callers receive sanitized application errors rather than raw diagnostics.

The guard establishes a poking boundary: untrusted code may try any well-typed
call, but only calls inside the proof's domain reach the operation.

## 7. Study the full pattern in ToolGate

[`midspiral/toolgate-lemmascript`](https://github.com/midspiral/toolgate-lemmascript)
applies this pattern to effectful agent tool calls. Its dispatcher decodes an
unknown request, invokes a guarded verified admission transition, replaces
state before the first `await`, and only then calls the registered executor.

That case study shows the division of responsibility:

```text
unknown bytes       structural decoder
well-shaped call    generated LemmaScript guard
admitted state      verified pure transition
external effect     trusted executor registry
```

The proof supplies the semantic policy. The generated guard makes that policy
the live entry condition. The dispatcher owns time, state, and effects.
