# lemmascript-guard — TODO

## pi `compaction` drop-in doesn't typecheck

`compaction.guarded.ts` fails with one error:
`TS2339: Property 'message' does not exist on type 'SessionTreeEntry'`.

Cause: a `forall` clause reads `entries[j].message`, which is valid only after the clause's
own `entries[j].type === "message"` narrows the union (`message` is on the `"message"` arm
only). The guard lowers `forall` to `for (let j = …; j < …; j++)`. TypeScript does not narrow
an index expression `entries[j]` when the index `j` is a reassigned variable, so the narrowing
is lost. (With a stable index it narrows fine — that is why most forall clauses are unaffected.)

Fix: in the forall lowering, hoist each `arr[<index>]` used in the body to a `const` at the
top of the loop body and rewrite references. A `const` is a stable reference, so the in-clause
discriminant check narrows it — the same const-alias narrowing the ordered clauses use.
Indexing an array has no side effect, so the hoist is sound.

After this: 45/45 non-empty drop-ins typecheck.
