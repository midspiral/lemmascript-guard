# lemmascript-guard — TODO

## Breadth sweep across the README case studies (2026-06-14)

Goal: generate a `.guarded.ts` drop-in for every verified core listed in
`LemmaScript/README.md` and check it typechecks — a fast way to harden the generator
(a drop-in is a dev-time tripwire: it turns an invariant/wiring violation into a loud,
located `PreconditionError` instead of a silent wrong answer).

**Result: 50 cores across 20 studies all generate; after dropping 5 empties, 45 drop-ins
remain and 41 typecheck** (was 40; henri `permissions` fixed — see below). Drop-ins were left in place (not committed by us — stash per
repo as needed). The isolated typecheck used a strict standalone `tsc` on `core + core.guarded.ts`,
counting only errors that land inside the `.guarded.ts` file.

### Landed this round (generator generalizations — clear-split + the sweep drove these)

- **Export boundary** — guard wraps only exported functions, via a new generic
  `exported: boolean` on LemmaScript's Raw IR (`rawir.ts` + `extract.ts`
  `getExportedDeclarations()`). Before this it wrapped *all* `extract` functions and
  broke on any `export { subset }` core. (eventab masked it by exporting everything.)
- **Signatures via `Parameters<typeof __core.fn>` / `ReturnType<…>`** — the drop-in never
  names or imports a core type, so it's immune to export hygiene (a module-private type
  used in an exported signature no longer breaks it). Replaced the earlier `import type`
  approach, which failed on ~14 cores (`Op`, `Tool`, `EdgeBase`, `Rule`, …).
- **Skip when no exported functions** — brownfield in-place verification often verifies
  non-exported helpers; emit nothing instead of an empty/`not a module` drop-in.
  (Dropped: hono `cookie`/`matcher.verified`, charmchat `provenance`, opencode `wildcard`,
  infisical `glob-subset`.)
- **Strict-tsconfig-clean output** — erasable `PreconditionError` (no parameter
  properties), `_`-prefixed unreferenced `checks_` params (for `noUnusedParameters`),
  `/* eslint-disable */` header.
- **Ordered, short-circuiting clauses** — each `//@ requires` lowers to a sequential
  `const __ok<i> = …; __cs.push(…); if (!__ok<i>) return __cs;` instead of one array
  literal. A failed clause stops evaluation (never evaluates a later clause that's
  ill-defined when an earlier one fails), and an earlier discriminant clause narrows the
  type for later clauses + their detail closures — matching how Dafny assumes earlier
  `requires` when checking a later clause. This fixed henri `permissions` (the
  cross-clause narrowing gap below) and re-typechecks all 31 on-disk drop-ins with no
  regression.

## OPEN — 3 drop-ins still don't typecheck (3 distinct gaps, all gnarlier brownfield cores)

| Core | Gap | Fix size |
|---|---|---|
| xyflow `getEdgeCenter`, `rectToBox` (`utils/edges/general.ts`, `utils/general.ts`) | **Destructured object param** — `extract` flattens `{sourceX,…}: T` into N params, so they no longer align with the core's length-1 `Parameters` tuple → `__P[i]` out of range | bounded |
| opencode `evaluate` (`permission/evaluate.ts`) | **Rest param** — `evaluate(p, pat, ...rulesets: Rule[][])`; a rest-tuple won't spread into a fixed-arity `checks_` (TS2556) | bounded |
| pi `compaction.ts` | **Spec field not on the declared type** — a clause reads `entry.message`, which the core only reaches via an `as` cast → not on `SessionTreeEntry` (TS2339) | hard |

**FIXED — henri `permissions.ts` (the relational lemma over `Req`):** cross-clause
narrowing — `req.tool` on a `Req` union is narrowed by a sibling `req.kind==="path"`
clause. Resolved by lowering clauses in order as short-circuiting statements (see
"Landed this round"): the discriminant clause now narrows `req` for the later clause.

**Recommendation:** the two *bounded* gaps (destructured object params, rest params) are
worth a generator fix → ~44/45. The one remaining *hard* gap (pi) reads a field behind an
`as` cast that isn't on the function's public signature — not expressible over the public
type; prefer recording as a known limitation over contorting the generator.

Sketch for the bounded fixes:
- **Destructuring**: type a param by `p.tsType` when it's primitive/safe (flattened field
  types are), else `Parameters<typeof>[i]`. Avoids the tuple-index mismatch without
  reintroducing the type-import problem. (Caveat: a named-type param *after* a destructured
  one shifts indices — rare; handle or document.)
- **Rest params**: detect a rest tail in the signature; type `checks_`/wrapper with a rest
  param too (or, since these have no `//@ requires`, emit an arg-free `checks_`).

## Other observations (not blockers)

- **Partial guards** (`//@ requires` clauses skipped with a warning — ghost `.dfy`
  predicates or quantifier forms the guard can't lower; never faked): colorwheel (2),
  github-star (1), quorum `domain` (2), quota `domain` (2), guardians `prov` (2)/`frame` (1),
  balanced-match (1), xyflow `general` (1), henri `permissions` (6)/`transcript` (14)/
  `edit` (2)/`session` (11). The drop-in still enforces the lowerable clauses; the rest land
  as `// SKIPPED …` comments. These are the "graph-shaped" studies the DESIGN predicted.
- **Empty guards** = brownfield **in-place** verification of non-exported functions; the
  drop-in pattern fundamentally doesn't fit there (nothing importable at the boundary).
- **clear-split** is the shipped second study (one-line import swap; local, generator
  private) — see `DESIGN_RUNTIME_CONTRACTS.md`. Its guarded `requires` are *invariants*,
  so they never fail in a bug-free app — the value is the tripwire, and it would have teeth
  if the shell ingested external/untrusted data (localStorage, URL share, API) the
  invariant can't cover.
