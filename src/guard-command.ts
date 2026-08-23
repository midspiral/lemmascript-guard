/**
 * `lemmascript-guard` — emit a drop-in `<file>.guarded.ts` that enforces each verified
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
 * unbounded quantifier) cannot be lowered. They are marked `// UNENFORCED` and the
 * generator BARKS — a loud, itemized report and a non-zero exit — so an incomplete
 * guard can never pass quietly as complete; never faked. Internal core-to-core calls
 * stay raw (`__core.*`); the proof covers those.
 */

import { writeFileSync } from "fs";
import * as path from "path";
import type { ParseExpr, RawExpr, RawFunction, RawModule, RawTsParam } from "./rawir.js";
// The module's import/export surface, read from the source with ts-morph — the Raw IR can't
// supply it (brownfield `extract` prunes to the verified slice). Lets us route each spec symbol
// to `__core.X` (same-module), a named import (cross-module), or skip+bark (genuine ghost).
import { surface, normSpec, type ImportRef } from "./surface.js";

class NotLowerable extends Error {}

// A `//@ requires` clause the guard cannot lower to a runtime check — recorded, never
// silently dropped: runGuard barks on these and exits non-zero (an incomplete guard
// that looks complete is the one thing worse than no guard).
interface Skip { fn: string; id: string; reason: string; src: string }

const GLOBALS = new Set(["Math", "Number", "undefined", "perm"]);

interface Ctx {
  params: Set<string>; bound: Set<string>; fns: Set<string>; hoist?: Map<string, string>;
  imports: Map<string, ImportRef>;     // local binding → source import (read-only)
  exports: Set<string>;                // the module's own exports (read-only)
  usedImports: Map<string, ImportRef>; // mutated: imports a lowered clause actually referenced
}

// ── RawExpr → executable TS (throws NotLowerable on a non-TS-resident symbol) ──
function lower(e: RawExpr, ctx: Ctx): string {
  switch (e.kind) {
    case "num": return String(e.value);
    case "bool": return String(e.value);
    case "str": return JSON.stringify(e.value);
    case "var": {
      if (ctx.bound.has(e.name) || ctx.params.has(e.name) || GLOBALS.has(e.name)) return e.name;
      // A spec-helper predicate (`wellFormed`, `isAllowed`, …). Route by where it actually lives:
      const imp = ctx.imports.get(e.name);
      if (imp && !imp.typeOnly) { ctx.usedImports.set(e.name, imp); return e.name; } // cross-module: re-import it
      if (ctx.exports.has(e.name)) return `__core.${e.name}`;                         // same-module export
      // Neither — unreachable from the drop-in: a `.dfy`-only ghost, or a real fn that's
      // unexported / not imported here. Can't reference it at runtime, so skip + bark.
      throw new NotLowerable(`unknown symbol '${e.name}' — not a module export or an import in this file`);
    }
    case "field": return `${lower(e.obj, ctx)}.${e.field}`;
    case "index": {
      const s = `${lower(e.obj, ctx)}[${lower(e.idx, ctx)}]`;
      return ctx.hoist?.get(s) ?? s;
    }
    case "call": return `${lower(e.fn, ctx)}(${e.args.map((a) => lower(a, ctx)).join(", ")})`;
    case "unop": return `(${e.op}${lower(e.expr, ctx)})`;
    case "conditional":
      return `(${lower(e.cond, ctx)} ? ${lower(e.then, ctx)} : ${lower(e.else, ctx)})`;
    case "arrayLiteral": return `[${e.elems.map((x) => lower(x, ctx)).join(", ")}]`;
    case "binop": {
      const l = () => lower(e.left, ctx), r = () => lower(e.right, ctx);
      if (e.op === "==>") return `(!(${l()}) || (${r()}))`;
      if (e.op === "<==>") return `((${l()}) === (${r()}))`;
      if (e.op === "in") return `__inOp(${l()}, ${r()})`; // map-key / seq-element / set membership
      return `(${l()} ${e.op} ${r()})`;
    }
    case "forall":
    case "exists": {
      const { lo, ubOp, ub } = quantRange(e, ctx);
      const inner: Ctx = { ...ctx, bound: new Set([...ctx.bound, e.var]) };
      const { decls, body } = loopBody(e.body, e.var, inner);
      const hit = e.kind === "forall" ? `!(${body})` : `(${body})`;
      const found = e.kind === "forall" ? "false" : "true";
      const dflt = e.kind === "forall" ? "true" : "false";
      return `(() => { for (let ${e.var} = ${lo}; ${e.var} ${ubOp} ${ub}; ${e.var}++) { ${decls}if (${hit}) return ${found}; } return ${dflt}; })()`;
    }
    default: throw new NotLowerable(`unsupported expression kind '${e.kind}'`);
  }
}

// A lowered forall/exists loop mutates its counter, so TS won't narrow an `arr[loopVar]`
// accessed for a field. Hoist each such access to a loop-body `const` (a stable reference TS
// does narrow); array indexing is side-effect-free, so the hoist preserves semantics.
function loopBody(bodyExpr: RawExpr, loopVar: string, inner: Ctx): { decls: string; body: string } {
  const hoist = new Map<string, string>();  // lowered `arr[idx]` → const name
  collectHoist(bodyExpr, loopVar, inner, hoist);
  const body = lower(bodyExpr, { ...inner, hoist });
  const decls = [...hoist].map(([expr, name]) => `const ${name} = ${expr}; `).join("");
  return { decls, body };
}

function collectHoist(e: RawExpr, loopVar: string, ctx: Ctx, hoist: Map<string, string>): void {
  if (e.kind === "field" && e.obj.kind === "index") {
    try {
      const ids = lower(e.obj.idx, ctx).match(/[A-Za-z_$][\w$]*/g);
      if (ids && ids.includes(loopVar)) {
        const key = lower(e.obj, ctx);
        if (!hoist.has(key)) hoist.set(key, `__e${hoist.size}`);
      }
    } catch { /* unlowerable index — leave it; it'll surface elsewhere */ }
  }
  switch (e.kind) {
    case "field": collectHoist(e.obj, loopVar, ctx, hoist); return;
    case "index": collectHoist(e.obj, loopVar, ctx, hoist); collectHoist(e.idx, loopVar, ctx, hoist); return;
    case "call": collectHoist(e.fn, loopVar, ctx, hoist); e.args.forEach((a) => collectHoist(a, loopVar, ctx, hoist)); return;
    case "binop": collectHoist(e.left, loopVar, ctx, hoist); collectHoist(e.right, loopVar, ctx, hoist); return;
    case "unop": collectHoist(e.expr, loopVar, ctx, hoist); return;
    case "conditional": collectHoist(e.cond, loopVar, ctx, hoist); collectHoist(e.then, loopVar, ctx, hoist); collectHoist(e.else, loopVar, ctx, hoist); return;
    case "arrayLiteral": e.elems.forEach((x) => collectHoist(x, loopVar, ctx, hoist)); return;
    default: return;  // nested forall/exists hoist their own; leaves stop here
  }
}

// Is `name` free in this expression? Quantifier/lambda binders shadow it. Range
// expressions must not mention their own loop variable: emitting `i < i + 1`
// as a JavaScript loop bound would not be a finite scan.
function mentionsVar(e: RawExpr, name: string): boolean {
  switch (e.kind) {
    case "var": return e.name === name;
    case "num": case "bigint": case "str": case "bool": case "result":
    case "emptyCollection": case "havoc": return false;
    case "field": return mentionsVar(e.obj, name);
    case "index": return mentionsVar(e.obj, name) || mentionsVar(e.idx, name);
    case "call": return mentionsVar(e.fn, name) || e.args.some((a) => mentionsVar(a, name));
    case "unop": case "nonNull": return mentionsVar(e.expr, name);
    case "conditional":
      return mentionsVar(e.cond, name) || mentionsVar(e.then, name) || mentionsVar(e.else, name);
    case "arrayLiteral": return e.elems.some((x) => mentionsVar(x, name));
    case "record":
      return (e.spread !== null && mentionsVar(e.spread, name))
        || e.fields.some((f) => mentionsVar(f.value, name));
    case "recordMerge": case "nullish":
      return mentionsVar(e.kind === "recordMerge" ? e.base : e.left, name)
        || mentionsVar(e.kind === "recordMerge" ? e.override : e.right, name);
    case "optChain":
      return mentionsVar(e.obj, name) || e.chain.some((step) =>
        step.kind === "call" ? step.args.some((a) => mentionsVar(a, name))
          : step.kind === "index" ? mentionsVar(step.idx, name) : false);
    case "binop": return mentionsVar(e.left, name) || mentionsVar(e.right, name);
    case "forall": case "exists": return e.var === name ? false : mentionsVar(e.body, name);
    case "lambda":
      if (e.params.some((p) => p.name === name) || Array.isArray(e.body)) return false;
      return mentionsVar(e.body, name);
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
  let dependentUpper = false;
  let dependentLower = false;
  for (const c of conj(q.body.left)) {
    if (c.kind !== "binop") continue;
    if (isVar(c.left) && (c.op === "<" || c.op === "<=")) {
      if (mentionsVar(c.right, q.var)) dependentUpper = true;
      else upper = { ub: lower(c.right, inner), strict: c.op === "<" };
    } else if (isVar(c.right) && (c.op === ">" || c.op === ">=")) {
      if (mentionsVar(c.left, q.var)) dependentUpper = true;
      else upper = { ub: lower(c.left, inner), strict: c.op === ">" };
    } else if (isVar(c.right) && (c.op === "<" || c.op === "<=")) {
      if (mentionsVar(c.left, q.var)) dependentLower = true;
      else lowerB = { expr: lower(c.left, inner), strict: c.op === "<" };
    } else if (isVar(c.left) && (c.op === ">" || c.op === ">=")) {
      if (mentionsVar(c.right, q.var)) dependentLower = true;
      else lowerB = { expr: lower(c.right, inner), strict: c.op === ">" };
    }
  }
  if (!upper) throw new NotLowerable(dependentUpper
    ? `upper bound for '${q.var}' depends on '${q.var}'`
    : `no upper bound found for '${q.var}'`);
  let lo: string;
  if (lowerB) lo = lowerB.strict ? `(${lowerB.expr}) + 1` : lowerB.expr;
  else if (q.varType === "nat") lo = "0";
  else throw new NotLowerable(dependentLower
    ? `lower bound for '${q.var}' depends on '${q.var}'`
    : `no lower bound found for '${q.var}'`);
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
// Clauses lower IN ORDER as short-circuiting statements (not one array literal) so a
// failed clause stops evaluation and earlier clauses narrow types for later ones —
// matching how Dafny assumes earlier `requires` when checking a later clause.
function buildChecks(fn: RawFunction, ctx: Ctx, parseExpr: ParseExpr): { lines: string[]; used: Set<string>; skipped: Skip[] } {
  const lines: string[] = [];
  const used = new Set<string>();  // params referenced by some clause's executable code
  const skipped: Skip[] = [];
  const scan = (s: string) => { for (const m of s.match(/[A-Za-z_$][\w$]*/g) ?? []) if (ctx.params.has(m)) used.add(m); };
  fn.requires.forEach((src, i) => {
    const id = `${fn.name}#${i}`;
    const ok = `__ok${i}`;
    try {
      const ast = parseExpr(src);
      const clauseLit = JSON.stringify(src);
      if (ast.kind === "forall") {
        const { lo, ubOp, ub } = quantRange(ast, ctx);
        const inner: Ctx = { ...ctx, bound: new Set([...ctx.bound, ast.var]) };
        const { decls, body } = loopBody(ast.body, ast.var, inner);
        scan(lo); scan(ub); scan(decls); scan(body);
        const w = `__w${i}`;
        lines.push(`  const ${w} = ((): number | undefined => { for (let ${ast.var} = ${lo}; ${ast.var} ${ubOp} ${ub}; ${ast.var}++) { ${decls}if (!(${body})) return ${ast.var}; } return undefined; })();`);
        lines.push(`  const ${ok} = (${w} === undefined);`);
        lines.push(`  __cs.push(__C(${JSON.stringify(id)}, ${clauseLit}, ${ok}, () => ({ ${JSON.stringify(ast.var)}: ${w} })));`);
      } else {
        const okExpr = lower(ast, ctx);
        const notes = new Map<string, string>();
        collectNotable(ast, ctx, notes);
        scan(okExpr); for (const [, v] of notes) scan(v);
        const detail = `{ ${[...notes].map(([k, v]) => `${JSON.stringify(k)}: ${v}`).join(", ")} }`;
        lines.push(`  const ${ok} = (${okExpr});`);
        lines.push(`  __cs.push(__C(${JSON.stringify(id)}, ${clauseLit}, ${ok}, () => (${detail})));`);
      }
      lines.push(`  if (!${ok}) return __cs;`);
    } catch (err) {
      if (!(err instanceof NotLowerable)) throw err;
      lines.push(`  // UNENFORCED ${id} (${err.message}): ${src}`);
      skipped.push({ fn: fn.name, id, reason: err.message, src });
    }
  });
  return { lines, used, skipped };
}

interface Binding { name: string; type: string; access: string; dflt?: string }

// Each spec param → its checks_ param type, the accessor over the wrapper's `args`, and any
// default (emitted verbatim as a native checks_ default).
function paramBinding(fn: RawFunction): Binding[] {
  const P = `__P_${fn.name}`;
  const tsParams = fn.tsParams ?? fn.params.map((p): RawTsParam => ({ kind: "simple", binds: [p.name] }));
  const out: Binding[] = [];
  const bind = (tp: { defaults?: Record<string, string> }, name: string, type: string, access: string) => {
    const dflt = tp.defaults?.[name];
    out.push(dflt !== undefined ? { name, type: `NonNullable<${type}>`, access, dflt } : { name, type, access });
  };
  tsParams.forEach((tp, i) => {
    if (tp.kind === "object")
      for (const f of tp.binds) bind(tp, f, `${P}[${i}][${JSON.stringify(f)}]`, `args[${i}].${f}`);
    else if (tp.kind === "rest")
      out.push({ name: tp.binds[0], type: `__Rest_${fn.name}`, access: `(args.slice(${i}) as __Rest_${fn.name})` });
    else
      bind(tp, tp.binds[0], `${P}[${i}]`, `args[${i}]`);
  });
  return out;
}

function callArgs(fn: RawFunction, binding: Binding[]): string {
  if (!fn.tsParams || fn.tsParams.every((tp) => tp.kind === "simple")) return "...args";
  return binding.map((b) => b.access).join(", ");
}

function emitFunction(fn: RawFunction, ctx: Ctx, binding: Binding[], parseExpr: ParseExpr): { block: string; skipped: Skip[] } {
  const { lines, used, skipped } = buildChecks(fn, ctx, parseExpr);
  const checksBody = [`  const __cs: __Check[] = [];`, ...lines, `  return __cs;`].join("\n");
  const usedAll = new Set(used);  // a param a sibling's default references is used, not underscored
  for (const b of binding) if (b.dflt) for (const m of b.dflt.match(/[A-Za-z_$][\w$]*/g) ?? []) if (ctx.params.has(m)) usedAll.add(m);
  const P = `__P_${fn.name}`;
  const checksParams = binding
    .map((b) => `${usedAll.has(b.name) ? b.name : "_" + b.name}: ${b.type}${b.dflt !== undefined ? ` = ${b.dflt}` : ""}`)
    .join(", ");
  const restAt = (fn.tsParams ?? []).findIndex((tp) => tp.kind === "rest");
  const typeDecls = [`type ${P} = Parameters<typeof __core.${fn.name}>;`];
  if (restAt >= 0) {
    typeDecls.push(`type __Drop_${fn.name}<__T extends unknown[], __N extends number, __Seen extends unknown[] = []> = __Seen["length"] extends __N ? __T : __T extends [unknown?, ...infer __Tail] ? __Drop_${fn.name}<__Tail, __N, [...__Seen, unknown]> : [];`);
    typeDecls.push(`type __Rest_${fn.name} = __Drop_${fn.name}<${P}, ${restAt}>;`);
  }
  const block = [
    ...typeDecls,
    `function checks_${fn.name}(${checksParams}): __Check[] {`,
    checksBody,
    `}`,
    `export function ${fn.name}(...args: ${P}): ReturnType<typeof __core.${fn.name}> {`,
    `  return __enforce(${JSON.stringify(fn.name)}, args, checks_${fn.name}(${callArgs(fn, binding)}), () => __core.${fn.name}(...args));`,
    `}`,
  ].join("\n");
  return { block, skipped };
}

// Emit import statements for the cross-module predicates a clause referenced, grouped by module
// (named imports merged, `.js`-normalized). Aliased imports keep `imported as local`.
function emitCrossImports(used: Map<string, ImportRef>): string[] {
  const named = new Map<string, string[]>();  // module → ["a", "b as c"]
  const other: string[] = [];                 // namespace / default lines
  for (const [local, ref] of used) {
    const mod = normSpec(ref.module);
    if (ref.kind === "named") {
      const spec = ref.imported === local ? ref.imported : `${ref.imported} as ${local}`;
      if (!named.has(mod)) named.set(mod, []);
      named.get(mod)!.push(spec);
    } else if (ref.kind === "namespace") other.push(`import * as ${local} from "${mod}";`);
    else other.push(`import ${local} from "${mod}";`);
  }
  const lines = [...named.entries()].sort(([a], [b]) => (a < b ? -1 : 1))
    .map(([mod, specs]) => `import { ${[...new Set(specs)].sort().join(", ")} } from "${mod}";`);
  return [...lines, ...other.sort()];
}

export function runGuard(raw: RawModule, outPath: string, parseExpr: ParseExpr): void {
  const base = path.basename(raw.file, ".ts");
  // Wrap only the export surface; unexported helpers stay raw (and aren't importable).
  const exportedFns = raw.functions.filter((f) => f.exported);
  if (exportedFns.length === 0) { console.log(`Skipped ${outPath} (no exported functions to guard)`); return; }
  const signatureSkips: Skip[] = exportedFns
    .filter((f) => f.typeParams.length > 0)
    .map((f) => ({
      fn: f.name,
      id: `${f.name}#signature`,
      reason: "generic function signatures are not preservable in 0.1",
      src: `type parameters <${f.typeParams.join(", ")}>`,
    }));
  const fns = exportedFns.filter((f) => f.typeParams.length === 0);
  const fnNames = new Set(fns.map((f) => f.name));
  const surf = surface(raw.file);                       // module import/export surface (from source)
  const usedImports = new Map<string, ImportRef>();     // cross-module predicates any clause referenced

  const perFn = fns.map((fn) => {
    const ctx: Ctx = {
      params: new Set(fn.params.map((p) => p.name)), bound: new Set(), fns: fnNames,
      imports: surf.imports, exports: surf.exports, usedImports,
    };
    const binding = paramBinding(fn);
    return { fn, binding, ...emitFunction(fn, ctx, binding, parseExpr) };
  });
  const blocks = perFn.map((x) => x.block);
  const signatureMarkers = signatureSkips.map((s) => `// UNENFORCED ${s.id} (${s.reason}): ${s.src}`);
  const allSkipped = [...signatureSkips, ...perFn.flatMap((x) => x.skipped)];
  const usesIn = blocks.some((b) => b.includes("__inOp("));
  const usesC = blocks.some((b) => b.includes("__C("));  // a file of clause-free functions never calls __C
  const usesPerm = fns.some((f) => f.requires.some((r) => /\bperm\s*\(/.test(r)));

  const canEntries = perFn.map(({ fn, binding }) =>
    `  ${fn.name}: (...args: __P_${fn.name}): boolean => __holds(checks_${fn.name}(${callArgs(fn, binding)})),`);

  const crossImports = emitCrossImports(usedImports);  // named imports for cross-module predicates

  const header = [
    `/* eslint-disable */`,
    `// ${base}.guarded.ts — GENERATED by \`lemmascript-guard\`. Do not edit.`,
    `// Drop-in for ${base}.ts: each function checks its //@ requires and throws`,
    `// PreconditionError on violation; \`can.*\` runs the same checks as booleans.`,
    ``,
    `import * as __core from "./${base}.js";`,  // explicit .js: required by NodeNext/node16, resolved to the .ts by bundler/tsx
    ...crossImports,                            // a spec-helper imported from another module is re-imported by name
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
    `    Object.defineProperty(this, "args", { enumerable: false });`,
    `    Object.defineProperty(this, "detail", { enumerable: false });`,
    `  }`,
    `}`,
    ``,
    `type __Check = { id: string; clause: string; ok: boolean; detail: () => unknown };`,
    ...(usesC ? [`const __C = (id: string, clause: string, ok: boolean, detail: () => unknown): __Check => ({ id, clause, ok, detail });`] : []),
    `function __enforce<R>(fn: string, args: unknown[], checks: __Check[], call: () => R): R {`,
    `  for (const c of checks) if (!c.ok) throw new PreconditionError(fn, c.clause, c.id, args, c.detail());`,
    `  return call();`,
    `}`,
    `const __holds = (checks: __Check[]): boolean => checks.every((c) => c.ok);`,
    ...(usesIn
      ? [`const __inOp = (x: unknown, c: unknown): boolean => Array.isArray(c) ? c.includes(x) : c instanceof Set ? c.has(x) : c instanceof Map ? c.has(x) : (!!c && typeof c === "object") ? Object.prototype.hasOwnProperty.call(c, x as PropertyKey) : false;`]
      : []),
    ...(usesPerm
      ? [
        `const __eq = (a: unknown, b: unknown): boolean => { if (a === b) return true; if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false; if (Array.isArray(a) || Array.isArray(b)) return Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((x, i) => __eq(x, b[i])); const ak = Object.keys(a), bk = Object.keys(b); return ak.length === bk.length && ak.every((k) => Object.prototype.hasOwnProperty.call(b, k) && __eq((a as any)[k], (b as any)[k])); };`,
        `const perm = (a: unknown, b: unknown): boolean => { if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false; const count = (xs: unknown[], x: unknown): number => xs.reduce((n: number, y) => n + (__eq(x, y) ? 1 : 0), 0); return a.every((x) => count(a, x) === count(b, x)); };`,
      ]
      : []),
  ].join("\n");

  const text = [header, "", ...blocks, ...signatureMarkers, "", "export const can = {", ...canEntries, "};", ""].join("\n");
  writeFileSync(outPath, text);
  console.log(`Wrote ${outPath} (${fns.length} functions guarded)`);

  // Bark on anything that prevents a complete protected boundary.
  if (allSkipped.length) {
    console.error(`\n✗ GUARD INCOMPLETE — ${path.basename(outPath)}: ${allSkipped.length} item(s) cannot form a complete runtime boundary.`);
    console.error(`  Do not use this generated artifact:`);
    for (const s of allSkipped) console.error(`    ${s.fn} :: ${s.id}  (${s.reason})\n      ${s.src}`);
    console.error(`  Make every item runtime-enforceable and signature-preserving before shipping.`);
    process.exitCode = 1;
  }
}
