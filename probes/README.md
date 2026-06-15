# probes/

Corpus audits for the guard generator, both self-contained (node builtins + `../src/guard.ts`):

- **`corpus-sweep.mts`** — regenerate every guard across the README case studies and bucket
  each unenforceable clause by why it couldn't be lowered. The generation/coverage view.
- **`typecheck-sweep.mts`** — run each study's own `tsc` and report only the errors in its
  `*.guarded.ts`. The completeness check: does every drop-in actually typecheck?

Run from `lemmascript-guard/`:

    npx tsx probes/corpus-sweep.mts     # generation + bark audit
    npx tsx probes/typecheck-sweep.mts  # do the drop-ins typecheck?

Both assume the case-study repos and `LemmaScript` are checked out **beside** this repo
(`../<study>-lemmascript`, `../LemmaScript`); missing studies are skipped, so a `—` / `no tsc`
row is a local-setup gap, not a failure.

The per-study mutation probes and the `probe.ts` tool they import are intentionally not checked
in — study-specific and exploratory; these two are the generic audits.
