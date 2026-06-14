# lemmascript-guard

A [LemmaScript](https://lemmascript.com) plugin.

`lsguard <file.ts>` generates `<file>.guarded.ts`, a drop-in for a verified core whose exported functions enforce their own `//@ requires` at runtime (throwing `PreconditionError`) before delegating, plus a `can.*` namespace of boolean predicates for render-time gating.
[Design](DESIGN_RUNTIME_CONTRACTS.md).

It is a downstream consumer of LemmaScript's frontend: it shells out to the public `lsc extract` for the Raw IR and imports the pure (ts-morph-free) `parseExpr`/IR types.
Expects a sibling `../LemmaScript` checkout, or set `$LEMMASCRIPT`.

```sh
npm install
npx tsx src/guard.ts path/to/core.ts     # → core.guarded.ts (next to core.ts)
```

In a project, mark a verified source with `//@ guarded` and regenerate the subset of its `LemmaScript-files.txt` that carries the directive:

```sh
../lemmascript-guard/check-guarded.sh
```

This regenerates only. The drift gate lives in the project's CI, exactly like `.dfy.gen`: regenerate, then
`git diff --exit-code -- '*.guarded.ts'`.
