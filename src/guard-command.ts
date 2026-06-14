/**
 * `lsc guard` — emit a drop-in `<file>.guarded.ts` that enforces each verified
 * function's `//@ requires` at runtime.
 *
 * Backend-neutral (like `extract`/`info`): reads the Raw IR and re-parses each
 * `//@ requires` string with the specparser, then lowers the resulting RawExpr
 * back to executable TypeScript. The generated module re-exports every function
 * at its original signature, each guarded: on a violated clause it throws
 * `PreconditionError(fn, clause, clauseId, args, detail)`; a `can.*` namespace
 * exposes the same per-clause checks as booleans for render-time gating.
 *
 * Clauses naming a symbol that is not TS-resident (a ghost `.dfy` predicate, an
 * unbounded quantifier) cannot be lowered — they are SKIPPED with a warning,
 * never faked. Internal core-to-core calls stay raw (`__core.*`); the proof
 * covers those.
 */

import { writeFileSync } from "fs";
import * as path from "path";
// Imported from the sibling LemmaScript checkout. `specparser` is pure (no ts-morph),
// so this cross-repo import pulls no toolchain internals — just the spec parser + IR types.
import type { RawExpr, RawFunction, RawModule } from "../../LemmaScript/tools/src/rawir.js";
import { parseExpr } from "../../LemmaScript/tools/src/specparser.js";

class NotLowerable extends Error {}

const GLOBALS = new Set(["Math", "Number", "undefined"]);

interface Ctx { params: Set<string>; bound: Set<string>; fns: Set<string>; }

// ── RawExpr → executable TS (throws NotLowerable on a non-TS-resident symbol) ──
function lower(e: RawExpr, ctx: Ctx): string {
  switch (e.kind) {
    case "num": return String(e.value);
    case "bool": return String(e.value);
    case "str": return JSON.stringify(e.value);
    case "var":
      if (ctx.bound.has(e.name) || ctx.params.has(e.name) || GLOBALS.has(e.name)) return e.name;
      if (ctx.fns.has(e.name)) return `__core.${e.name}`;
      throw new NotLowerable(`unknown symbol '${e.name}' (not a param, bound var, or module function)`);
    case "field": return `${lower(e.obj, ctx)}.${e.field}`;
    case "index": return `${lower(e.obj, ctx)}[${lower(e.idx, ctx)}]`;
    case "call": return `${lower(e.fn, ctx)}(${e.args.map((a) => lower(a, ctx)).join(", ")})`;
    case "unop": return `(${e.op}${lower(e.expr, ctx)})`;
    case "conditional":
      return `(${lower(e.cond, ctx)} ? ${lower(e.then, ctx)} : ${lower(e.else, ctx)})`;
    case "arrayLiteral": return `[${e.elems.map((x) => lower(x, ctx)).join(", ")}]`;
    case "binop": {
      const l = () => lower(e.left, ctx), r = () => lower(e.right, ctx);
      if (e.op === "==>") return `(!(${l()}) || (${r()}))`;
      if (e.op === "<==>") return `((${l()}) === (${r()}))`;
      if (e.op === "in") throw new NotLowerable("'in' membership not yet lowered");
      return `(${l()} ${e.op} ${r()})`;
    }
    case "forall":
    case "exists": {
      const { lo, ubOp, ub } = quantRange(e, ctx);
      const inner: Ctx = { ...ctx, bound: new Set([...ctx.bound, e.var]) };
      const body = lower(e.body, inner);
      const hit = e.kind === "forall" ? `!(${body})` : `(${body})`;
      const found = e.kind === "forall" ? "false" : "true";
      const dflt = e.kind === "forall" ? "true" : "false";
      return `(() => { for (let ${e.var} = ${lo}; ${e.var} ${ubOp} ${ub}; ${e.var}++) { if (${hit}) return ${found}; } return ${dflt}; })()`;
    }
    default: throw new NotLowerable(`unsupported expression kind '${e.kind}'`);
  }
}

// Extract a sound finite iteration range [lo, ub) for the quantified var from a
// `lo <= v && v < ub ==> P` antecedent. Both bounds must be found (or var is a
// nat) — guessing would risk an unsound under-scan. Throws otherwise.
function quantRange(q: Extract<RawExpr, { kind: "forall" | "exists" }>, ctx: Ctx):
  { lo: string; ubOp: string; ub: string } {
  if (q.body.kind !== "binop" || q.body.op !== "==>")
    throw new NotLowerable(`quantifier over '${q.var}' has no bounding antecedent`);
  const inner: Ctx = { ...ctx, bound: new Set([...ctx.bound, q.var]) };
  const isVar = (x: RawExpr) => x.kind === "var" && x.name === q.var;
  const conj = (e: RawExpr): RawExpr[] =>
    e.kind === "binop" && e.op === "&&" ? [...conj(e.left), ...conj(e.right)] : [e];

  let upper: { ub: string; strict: boolean } | null = null;
  let lowerB: { expr: string; strict: boolean } | null = null;
  for (const c of conj(q.body.left)) {
    if (c.kind !== "binop") continue;
    if (isVar(c.left) && (c.op === "<" || c.op === "<=")) upper = { ub: lower(c.right, inner), strict: c.op === "<" };
    else if (isVar(c.right) && (c.op === ">" || c.op === ">=")) upper = { ub: lower(c.left, inner), strict: c.op === ">" };
    else if (isVar(c.right) && (c.op === "<" || c.op === "<=")) lowerB = { expr: lower(c.left, inner), strict: c.op === "<" };
    else if (isVar(c.left) && (c.op === ">" || c.op === ">=")) lowerB = { expr: lower(c.right, inner), strict: c.op === ">" };
  }
  if (!upper) throw new NotLowerable(`no upper bound found for '${q.var}'`);
  let lo: string;
  if (lowerB) lo = lowerB.strict ? `(${lowerB.expr}) + 1` : lowerB.expr;
  else if (q.varType === "nat") lo = "0";
  else throw new NotLowerable(`no lower bound found for '${q.var}'`);
  return { lo, ubOp: upper.strict ? "<" : "<=", ub: upper.ub };
}

// ── human-readable label for a sub-expression (spec text, bare names) ──
function render(e: RawExpr): string {
  switch (e.kind) {
    case "num": return String(e.value);
    case "bool": return String(e.value);
    case "str": return JSON.stringify(e.value);
    case "var": return e.name;
    case "field": return `${render(e.obj)}.${e.field}`;
    case "index": return `${render(e.obj)}[${render(e.idx)}]`;
    case "call": return `${render(e.fn)}(${e.args.map(render).join(", ")})`;
    case "unop": return `${e.op}${render(e.expr)}`;
    case "binop": return `${render(e.left)} ${e.op} ${render(e.right)}`;
    case "conditional": return `${render(e.cond)} ? ${render(e.then)} : ${render(e.else)}`;
    default: return "?";
  }
}

// Maximal "notable" sub-expressions (calls / field / index / param vars) whose
// runtime values explain a failure. Recurses through operators only.
function collectNotable(e: RawExpr, ctx: Ctx, out: Map<string, string>): void {
  switch (e.kind) {
    case "call": case "field": case "index": {
      try { out.set(render(e), lower(e, ctx)); } catch { /* skip unlowerable leaf */ }
      return;
    }
    case "var":
      if (ctx.params.has(e.name)) out.set(e.name, e.name);
      return;
    case "binop": collectNotable(e.left, ctx, out); collectNotable(e.right, ctx, out); return;
    case "unop": collectNotable(e.expr, ctx, out); return;
    case "conditional":
      collectNotable(e.cond, ctx, out); collectNotable(e.then, ctx, out); collectNotable(e.else, ctx, out); return;
    default: return;
  }
}

// ── per-function check table ──────────────────────────────────────────
function buildChecks(fn: RawFunction, ctx: Ctx): { preamble: string[]; entries: string[]; skipped: string[]; used: Set<string> } {
  const preamble: string[] = [], entries: string[] = [], skipped: string[] = [];
  const used = new Set<string>();  // params referenced by some clause's executable code
  const scan = (s: string) => { for (const m of s.match(/[A-Za-z_$][\w$]*/g) ?? []) if (ctx.params.has(m)) used.add(m); };
  fn.requires.forEach((src, i) => {
    const id = `${fn.name}#${i}`;
    try {
      const ast = parseExpr(src);
      const clauseLit = JSON.stringify(src);
      if (ast.kind === "forall") {
        const { lo, ubOp, ub } = quantRange(ast, ctx);
        const inner: Ctx = { ...ctx, bound: new Set([...ctx.bound, ast.var]) };
        const body = lower(ast.body, inner);
        scan(lo); scan(ub); scan(body);
        const w = `__w${i}`;
        preamble.push(`  const ${w} = ((): number => { for (let ${ast.var} = ${lo}; ${ast.var} ${ubOp} ${ub}; ${ast.var}++) { if (!(${body})) return ${ast.var}; } return -1; })();`);
        entries.push(`    __C(${JSON.stringify(id)}, ${clauseLit}, ${w} === -1, () => ({ ${JSON.stringify(ast.var)}: ${w} })),`);
      } else {
        const ok = lower(ast, ctx);
        const notes = new Map<string, string>();
        collectNotable(ast, ctx, notes);
        scan(ok); for (const [, v] of notes) scan(v);
        const detail = `{ ${[...notes].map(([k, v]) => `${JSON.stringify(k)}: ${v}`).join(", ")} }`;
        entries.push(`    __C(${JSON.stringify(id)}, ${clauseLit}, (${ok}), () => (${detail})),`);
      }
    } catch (err) {
      if (!(err instanceof NotLowerable)) throw err;
      skipped.push(`  // SKIPPED ${id} (${err.message}): ${src}`);
      console.warn(`  warning: ${fn.name} — unlowerable clause skipped (${err.message}): ${src}`);
    }
  });
  return { preamble, entries, skipped, used };
}

function sig(fn: RawFunction): string {
  const tp = fn.typeParams.length ? `<${fn.typeParams.join(", ")}>` : "";
  const params = fn.params.map((p) => `${p.name}: ${p.tsType}`).join(", ");
  return `${tp}(${params}): ${fn.returnType}`;
}
const argList = (fn: RawFunction) => fn.params.map((p) => p.name).join(", ");

function emitFunction(fn: RawFunction, ctx: Ctx): string {
  const { preamble, entries, skipped, used } = buildChecks(fn, ctx);
  const checksBody = [...skipped, ...preamble, `  return [`, ...entries, `  ];`].join("\n");
  const args = argList(fn);
  // Underscore params no clause references (TS skips `_`-prefixed under noUnusedParameters).
  const checksParams = fn.params.map((p) => `${used.has(p.name) ? p.name : "_" + p.name}: ${p.tsType}`).join(", ");
  return [
    `function checks_${fn.name}(${checksParams}): __Check[] {`,
    checksBody,
    `}`,
    `export function ${fn.name}${sig(fn)} {`,
    `  return __enforce(${JSON.stringify(fn.name)}, [${args}], checks_${fn.name}(${args}), () => __core.${fn.name}(${args}));`,
    `}`,
  ].join("\n");
}

export function runGuard(raw: RawModule, outPath: string): void {
  const base = path.basename(raw.file, ".ts");
  // Wrap only the export surface; unexported helpers stay raw (and aren't importable).
  const fns = raw.functions.filter((f) => f.exported);
  const fnNames = new Set(fns.map((f) => f.name));

  const blocks = fns.map((fn) => {
    const ctx: Ctx = { params: new Set(fn.params.map((p) => p.name)), bound: new Set(), fns: fnNames };
    return emitFunction(fn, ctx);
  });

  const canEntries = fns.map((fn) =>
    `  ${fn.name}: (${fn.params.map((p) => `${p.name}: ${p.tsType}`).join(", ")}): boolean => __holds(checks_${fn.name}(${argList(fn)})),`);

  // Named types the wrapped signatures reference (params + returns) — import them
  // from the core so the drop-in typechecks. Primitives carry no decl, so a token
  // matching a module type-decl name is exactly a named type to import.
  const declared = new Set(raw.typeDecls.map((d) => d.name));
  const used = new Set<string>();
  for (const fn of fns)
    for (const t of [fn.returnType, ...fn.params.map((p) => p.tsType)])
      for (const tok of t.match(/[A-Za-z_$][\w$]*/g) ?? []) if (declared.has(tok)) used.add(tok);
  const typeImport = used.size ? `import type { ${[...used].sort().join(", ")} } from "./${base}";` : null;

  const header = [
    `/* eslint-disable */`,
    `// ${base}.guarded.ts — GENERATED by \`lsc guard\`. Do not edit.`,
    `// Drop-in for ${base}.ts: each function checks its //@ requires and throws`,
    `// PreconditionError on violation; \`can.*\` runs the same checks as booleans.`,
    ``,
    `import * as __core from "./${base}";`,
    ...(typeImport ? [typeImport] : []),
    ``,
    `export class PreconditionError extends Error {`,
    `  readonly fn: string;`,
    `  readonly clause: string;`,
    `  readonly clauseId: string;`,
    `  readonly args: unknown[];`,
    `  readonly detail: unknown;`,
    `  constructor(fn: string, clause: string, clauseId: string, args: unknown[], detail: unknown) {`,
    `    super(\`precondition failed in \${fn}: \${clause}\`);`,
    `    this.name = "PreconditionError";`,
    `    this.fn = fn; this.clause = clause; this.clauseId = clauseId; this.args = args; this.detail = detail;`,
    `  }`,
    `}`,
    ``,
    `type __Check = { id: string; clause: string; ok: boolean; detail: () => unknown };`,
    `const __C = (id: string, clause: string, ok: boolean, detail: () => unknown): __Check => ({ id, clause, ok, detail });`,
    `function __enforce<R>(fn: string, args: unknown[], checks: __Check[], call: () => R): R {`,
    `  for (const c of checks) if (!c.ok) throw new PreconditionError(fn, c.clause, c.id, args, c.detail());`,
    `  return call();`,
    `}`,
    `const __holds = (checks: __Check[]): boolean => checks.every((c) => c.ok);`,
  ].join("\n");

  const text = [header, "", ...blocks, "", "export const can = {", ...canEntries, "};", ""].join("\n");
  writeFileSync(outPath, text);
  console.log(`Wrote ${outPath} (${fns.length} functions guarded)`);
}
