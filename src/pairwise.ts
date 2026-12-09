/**
 * Range extraction and O(N) pairwise quantifier matching for `lemmascript-guard`.
 *
 * Shared range parsing serves both general bounded `forall`/`exists` lowering and
 * pairwise distinctness/disjointness recognition:
 *   - Distinctness: `forall i in [lo, ub): forall j in (i, ub): f(i) !== f(j)`
 *     (or `j in [lo, ub)` with `i !== j`) -> `__distinct(lo, hi, i => f(i))`
 *   - Disjointness: `forall i in [lo1, ub1): forall j in [lo2, ub2): f(i) !== g(j)`
 *     (independent ranges) -> `__disjoint(lo1, hi1, i => f(i), lo2, hi2, j => g(j))`
 *
 * Any extra antecedent predicate or unsupported shape returns null so the caller
 * falls back to the general nested loop without compromising soundness.
 */

import type { RawExpr } from "./rawir.js";

export interface ParsedRange {
  loRaw: RawExpr;
  loStrict: boolean;
  ubRaw: RawExpr;
  ubStrict: boolean;
  extras: RawExpr[];
  multiBounds: boolean;
}

export type PairwiseMatch =
  | { kind: "distinct"; varName: string; range: ParsedRange; key: RawExpr }
  | {
      kind: "disjoint";
      outerVar: string;
      outerRange: ParsedRange;
      outerKey: RawExpr;
      innerVar: string;
      innerRange: ParsedRange;
      innerKey: RawExpr;
    };

// Is `name` free in `e`? Quantifier/lambda binders shadow it.
export function mentionsVar(e: RawExpr, name: string): boolean {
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

// Extract raw lower/upper bounds and any non-bound conjuncts from a `lo <= v && v < ub ==> P`
// antecedent. Returns a descriptive error string when bounds are missing or self-dependent.
export function parseQuantRange(
  q: Extract<RawExpr, { kind: "forall" | "exists" }>,
): { ok: true; range: ParsedRange } | { ok: false; reason: string } {
  if (q.body.kind !== "binop" || q.body.op !== "==>") {
    return { ok: false, reason: `quantifier over '${q.var}' has no bounding antecedent` };
  }
  const isVar = (x: RawExpr) => x.kind === "var" && x.name === q.var;
  const conj = (e: RawExpr): RawExpr[] =>
    e.kind === "binop" && e.op === "&&" ? [...conj(e.left), ...conj(e.right)] : [e];

  let upper: { raw: RawExpr; strict: boolean } | null = null;
  let lower: { raw: RawExpr; strict: boolean } | null = null;
  let dependentUpper = false;
  let dependentLower = false;
  let multiBounds = false;
  const extras: RawExpr[] = [];

  for (const c of conj(q.body.left)) {
    if (c.kind === "binop") {
      if (isVar(c.left) && (c.op === "<" || c.op === "<=")) {
        if (mentionsVar(c.right, q.var)) dependentUpper = true;
        else { if (upper) multiBounds = true; upper = { raw: c.right, strict: c.op === "<" }; }
        continue;
      }
      if (isVar(c.right) && (c.op === ">" || c.op === ">=")) {
        if (mentionsVar(c.left, q.var)) dependentUpper = true;
        else { if (upper) multiBounds = true; upper = { raw: c.left, strict: c.op === ">" }; }
        continue;
      }
      if (isVar(c.right) && (c.op === "<" || c.op === "<=")) {
        if (mentionsVar(c.left, q.var)) dependentLower = true;
        else { if (lower) multiBounds = true; lower = { raw: c.left, strict: c.op === "<" }; }
        continue;
      }
      if (isVar(c.left) && (c.op === ">" || c.op === ">=")) {
        if (mentionsVar(c.right, q.var)) dependentLower = true;
        else { if (lower) multiBounds = true; lower = { raw: c.right, strict: c.op === ">" }; }
        continue;
      }
    }
    extras.push(c);
  }

  if (!upper) {
    return {
      ok: false,
      reason: dependentUpper
        ? `upper bound for '${q.var}' depends on '${q.var}'`
        : `no upper bound found for '${q.var}'`,
    };
  }
  let loRaw: RawExpr;
  let loStrict: boolean;
  if (lower) {
    loRaw = lower.raw;
    loStrict = lower.strict;
  } else if (q.varType === "nat") {
    loRaw = { kind: "num", value: 0 };
    loStrict = false;
  } else {
    return {
      ok: false,
      reason: dependentLower
        ? `lower bound for '${q.var}' depends on '${q.var}'`
        : `no lower bound found for '${q.var}'`,
    };
  }
  return {
    ok: true,
    range: { loRaw, loStrict, ubRaw: upper.raw, ubStrict: upper.strict, extras, multiBounds },
  };
}

function alphaEqual(a: RawExpr, v1: string | null, b: RawExpr, v2: string | null): boolean {
  if (a.kind === "var") {
    if (v1 !== null && a.name === v1) return b.kind === "var" && b.name === v2;
    if (v2 !== null && b.kind === "var" && b.name === v2) return false;
    return b.kind === "var" && a.name === b.name;
  }
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "num": case "bigint": case "str": case "bool":
      return a.value === (b as typeof a).value;
    case "result": return true;
    case "unop": return a.op === (b as typeof a).op && alphaEqual(a.expr, v1, (b as typeof a).expr, v2);
    case "binop":
      return a.op === (b as typeof a).op
        && alphaEqual(a.left, v1, (b as typeof a).left, v2)
        && alphaEqual(a.right, v1, (b as typeof a).right, v2);
    case "field":
      return a.field === (b as typeof a).field && alphaEqual(a.obj, v1, (b as typeof a).obj, v2);
    case "index":
      return alphaEqual(a.obj, v1, (b as typeof a).obj, v2) && alphaEqual(a.idx, v1, (b as typeof a).idx, v2);
    case "call": {
      const bc = b as typeof a;
      return a.args.length === bc.args.length && alphaEqual(a.fn, v1, bc.fn, v2)
        && a.args.every((arg, k) => alphaEqual(arg, v1, bc.args[k], v2));
    }
    case "conditional": {
      const bc = b as typeof a;
      return alphaEqual(a.cond, v1, bc.cond, v2)
        && alphaEqual(a.then, v1, bc.then, v2)
        && alphaEqual(a.else, v1, bc.else, v2);
    }
    case "arrayLiteral": {
      const ba = b as typeof a;
      return a.elems.length === ba.elems.length && a.elems.every((el, k) => alphaEqual(el, v1, ba.elems[k], v2));
    }
    default: return false;
  }
}

function extractNeq(e: RawExpr): [RawExpr, RawExpr] | null {
  if (e.kind === "binop" && e.op === "!==") return [e.left, e.right];
  if (e.kind === "unop" && e.op === "!" && e.expr.kind === "binop" && e.expr.op === "===") {
    return [e.expr.left, e.expr.right];
  }
  return null;
}

function isVarNeq(e: RawExpr, v1: string, v2: string): boolean {
  const pair = extractNeq(e);
  if (!pair) return false;
  const [l, r] = pair;
  return l.kind === "var" && r.kind === "var"
    && ((l.name === v1 && r.name === v2) || (l.name === v2 && r.name === v1));
}

function isPlusOneOf(expr: RawExpr, strict: boolean, varName: string): boolean {
  if (strict) return expr.kind === "var" && expr.name === varName;
  if (expr.kind !== "binop" || expr.op !== "+") return false;
  return (expr.left.kind === "var" && expr.left.name === varName && expr.right.kind === "num" && expr.right.value === 1)
    || (expr.right.kind === "var" && expr.right.name === varName && expr.left.kind === "num" && expr.left.value === 1);
}

export function matchPairwiseForall(outer: Extract<RawExpr, { kind: "forall" }>): PairwiseMatch | null {
  if (outer.body.kind !== "binop" || outer.body.op !== "==>") return null;
  const inner = outer.body.right;
  if (inner.kind !== "forall" || inner.var === outer.var) return null;
  if (inner.body.kind !== "binop" || inner.body.op !== "==>") return null;

  const r1 = parseQuantRange(outer);
  if (!r1.ok || r1.range.multiBounds || r1.range.extras.length > 0) return null;
  const r2 = parseQuantRange(inner);
  if (!r2.ok || r2.range.multiBounds) return null;

  let consequent: RawExpr = inner.body.right;
  let hasNeqGuard = false;
  if (r2.range.extras.length === 1 && isVarNeq(r2.range.extras[0], outer.var, inner.var)) {
    hasNeqGuard = true;
  } else if (r2.range.extras.length > 0) {
    return null;
  }
  if (!hasNeqGuard && consequent.kind === "binop" && consequent.op === "==>"
    && isVarNeq(consequent.left, outer.var, inner.var)) {
    hasNeqGuard = true;
    consequent = consequent.right;
  }

  const neq = extractNeq(consequent);
  if (!neq) return null;
  const [lhs, rhs] = neq;

  let outerKey: RawExpr;
  let innerKey: RawExpr;
  if (!mentionsVar(lhs, inner.var) && !mentionsVar(rhs, outer.var)) {
    outerKey = lhs; innerKey = rhs;
  } else if (!mentionsVar(lhs, outer.var) && !mentionsVar(rhs, inner.var)) {
    outerKey = rhs; innerKey = lhs;
  } else {
    return null;
  }

  const sameUpper = r1.range.ubStrict === r2.range.ubStrict && alphaEqual(r1.range.ubRaw, null, r2.range.ubRaw, null);
  const sameLower = r1.range.loStrict === r2.range.loStrict && alphaEqual(r1.range.loRaw, null, r2.range.loRaw, null);

  if (((!hasNeqGuard && sameUpper && isPlusOneOf(r2.range.loRaw, r2.range.loStrict, outer.var))
      || (hasNeqGuard && sameUpper && sameLower))
    && alphaEqual(outerKey, outer.var, innerKey, inner.var)) {
    return { kind: "distinct", varName: outer.var, range: r1.range, key: outerKey };
  }

  if (!hasNeqGuard && !mentionsVar(r2.range.loRaw, outer.var) && !mentionsVar(r2.range.ubRaw, outer.var)) {
    return {
      kind: "disjoint",
      outerVar: outer.var,
      outerRange: r1.range,
      outerKey,
      innerVar: inner.var,
      innerRange: r2.range,
      innerKey,
    };
  }
  return null;
}
