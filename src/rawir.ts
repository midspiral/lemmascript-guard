/**
 * The subset of LemmaScript's public `lsc extract` JSON consumed by the guard.
 *
 * These are deliberately local structural types. The npm package consumes the
 * CLI's JSON contract without importing TypeScript source from a LemmaScript
 * checkout.
 */

export type RawChainStep =
  | { kind: "field"; name: string }
  | { kind: "call"; args: RawExpr[] }
  | { kind: "index"; idx: RawExpr };

export type RawExpr =
  | { kind: "var"; name: string }
  | { kind: "num"; value: number }
  | { kind: "bigint"; value: string }
  | { kind: "str"; value: string }
  | { kind: "bool"; value: boolean }
  | { kind: "binop"; op: string; left: RawExpr; right: RawExpr }
  | { kind: "unop"; op: string; expr: RawExpr }
  | { kind: "call"; fn: RawExpr; args: RawExpr[] }
  | { kind: "index"; obj: RawExpr; idx: RawExpr }
  | { kind: "field"; obj: RawExpr; field: string }
  | { kind: "record"; spread: RawExpr | null; fields: { name: string; value: RawExpr }[] }
  | { kind: "recordMerge"; base: RawExpr; override: RawExpr }
  | { kind: "arrayLiteral"; elems: RawExpr[] }
  | { kind: "lambda"; params: { name: string; tsType?: string }[]; body: RawExpr | unknown[]; returnTsType?: string }
  | { kind: "conditional"; cond: RawExpr; then: RawExpr; else: RawExpr }
  | { kind: "optChain"; obj: RawExpr; chain: RawChainStep[] }
  | { kind: "nullish"; left: RawExpr; right: RawExpr }
  | { kind: "emptyCollection"; collectionType: "Map" | "Set"; tsType: string; initElems?: RawExpr[] }
  | { kind: "nonNull"; expr: RawExpr }
  | { kind: "result" }
  | { kind: "forall"; var: string; varType: string; body: RawExpr }
  | { kind: "exists"; var: string; varType: string; body: RawExpr }
  | { kind: "havoc"; tsType: string };

export interface RawParam {
  name: string;
  tsType: string;
}

export interface RawTsParam {
  kind: "simple" | "object" | "rest";
  binds: string[];
  defaults?: Record<string, string>;
}

export interface RawFunction {
  name: string;
  exported: boolean;
  typeParams: string[];
  params: RawParam[];
  tsParams?: RawTsParam[];
  requires: string[];
}

export interface RawModule {
  file: string;
  functions: RawFunction[];
}

export type ParseExpr = (input: string) => RawExpr;
