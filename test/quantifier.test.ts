import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import test from "node:test";
import { runGuard } from "../src/guard-command.js";
import type { ParseExpr, RawFunction, RawModule } from "../src/rawir.js";

const parserSpecifier = import.meta.resolve("lemmascript/tools/dist/specparser.js");
const { parseExpr } = await import(parserSpecifier) as { parseExpr: ParseExpr };

function rawFunction(name: string, requires: string[]): RawFunction {
  return {
    name,
    exported: true,
    typeParams: [],
    params: [],
    tsParams: [],
    requires,
  };
}

async function inFixture<T>(source: string, fn: (paths: { core: string; guarded: string }) => Promise<T>): Promise<T> {
  const dir = mkdtempSync(path.join(tmpdir(), "lemmascript-guard-quantifier-"));
  const core = path.join(dir, "core.ts");
  const guarded = path.join(dir, "core.guarded.ts");
  writeFileSync(core, source);
  try {
    return await fn({ core, guarded });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("forall reports a failing witness at -1 instead of treating it as success", async () => {
  const clause = "forall(i: int, -1 <= i && i < 0 ==> false)";
  await inFixture(
    `export function acceptsImpossibleRange(): number {\n  //@ requires ${clause}\n  return 1\n}\n`,
    async ({ core, guarded }) => {
      const raw: RawModule = { file: core, functions: [rawFunction("acceptsImpossibleRange", [clause])] };
      runGuard(raw, guarded, parseExpr);

      const generated = await import(`${pathToFileURL(guarded).href}?case=negative-witness`) as {
        acceptsImpossibleRange(): number;
        can: { acceptsImpossibleRange(): boolean };
      };
      assert.equal(generated.can.acceptsImpossibleRange(), false);
      assert.throws(
        () => generated.acceptsImpossibleRange(),
        (error: unknown) => {
          const e = error as { name?: string; clauseId?: string; detail?: unknown };
          assert.equal(e.name, "PreconditionError");
          assert.equal(e.clauseId, "acceptsImpossibleRange#0");
          assert.deepEqual(e.detail, { i: -1 });
          return true;
        },
      );
    },
  );
});

test("a quantified bound that depends on its own variable barks instead of emitting a loop", async () => {
  const clause = "forall(i: nat, i < i + 1 ==> true)";
  await inFixture(
    `export function selfBounded(): number {\n  //@ requires ${clause}\n  return 1\n}\n`,
    async ({ core, guarded }) => {
      const raw: RawModule = { file: core, functions: [rawFunction("selfBounded", [clause])] };
      const priorExitCode = process.exitCode;
      const priorError = console.error;
      const errors: string[] = [];
      console.error = (...args: unknown[]) => { errors.push(args.map(String).join(" ")); };
      try {
        runGuard(raw, guarded, parseExpr);
        assert.equal(process.exitCode, 1);
      } finally {
        console.error = priorError;
        process.exitCode = priorExitCode;
      }

      assert.match(errors.join("\n"), /upper bound for 'i' depends on 'i'/);
      assert.match(readFileSync(guarded, "utf8"), /UNENFORCED selfBounded#0/);
    },
  );
});

test("pairwise distinctness forall lowers to O(N) Map check with exact smallest witness and NaN/-0 semantics", async () => {
  const triClause = "forall(i, 0 <= i && i < xs.length ==> forall(j, i < j && j < xs.length ==> xs[i] !== xs[j]))";
  const offDiagClause = "forall(i, 0 <= i && i < xs.length ==> forall(j, 0 <= j && j < xs.length && i !== j ==> xs[i] !== xs[j]))";
  const fnTri: RawFunction = {
    name: "distinctTri",
    exported: true,
    typeParams: [],
    params: [{ name: "xs", tsType: "unknown[]" }],
    tsParams: [{ kind: "simple", binds: ["xs"] }],
    requires: [triClause],
  };
  const fnOff: RawFunction = {
    name: "distinctOff",
    exported: true,
    typeParams: [],
    params: [{ name: "xs", tsType: "unknown[]" }],
    tsParams: [{ kind: "simple", binds: ["xs"] }],
    requires: [offDiagClause],
  };

  await inFixture(
    [
      `export function distinctTri(xs: unknown[]): number {`,
      `  //@ requires ${triClause}`,
      `  return xs.length;`,
      `}`,
      `export function distinctOff(xs: unknown[]): number {`,
      `  //@ requires ${offDiagClause}`,
      `  return xs.length;`,
      `}`,
    ].join("\n") + "\n",
    async ({ core, guarded }) => {
      runGuard({ file: core, functions: [fnTri, fnOff] }, guarded, parseExpr);
      const emitted = readFileSync(guarded, "utf8");
      assert.match(emitted, /new Map<unknown, number>\(\)/);
      assert.doesNotMatch(emitted, /for \(let j =/);

      const mod = await import(`${pathToFileURL(guarded).href}?case=pairwise-distinct`) as {
        distinctTri(xs: unknown[]): number;
        distinctOff(xs: unknown[]): number;
        can: { distinctTri(xs: unknown[]): boolean; distinctOff(xs: unknown[]): boolean };
      };

      for (const [name, fn, canFn] of [
        ["distinctTri", mod.distinctTri, mod.can.distinctTri],
        ["distinctOff", mod.distinctOff, mod.can.distinctOff],
      ] as const) {
        // Empty, singleton, distinct
        assert.equal(fn([]), 0);
        assert.equal(fn(["a"]), 1);
        assert.equal(fn(["a", "b", "c"]), 3);
        // NaN !== NaN is true in JS — must pass!
        assert.equal(canFn([Number.NaN, Number.NaN]), true);
        assert.equal(fn([Number.NaN, Number.NaN]), 2);
        // -0 !== +0 is false in JS — must fail with witness 0!
        assert.equal(canFn([-0, +0]), false);
        assert.throws(
          () => fn([-0, +0]),
          (err: unknown) => {
            const e = err as { name?: string; clauseId?: string; detail?: unknown };
            assert.equal(e.name, "PreconditionError");
            assert.equal(e.clauseId, `${name}#0`);
            assert.deepEqual(e.detail, { i: 0 });
            return true;
          },
        );
        // Exact smallest failing witness: "y" repeats earlier (indices 1,2) than "x" (0,3),
        // but the nested loop fails at i = 0 first.
        assert.throws(
          () => fn(["x", "y", "y", "x"]),
          (err: unknown) => {
            const e = err as { detail?: unknown };
            assert.deepEqual(e.detail, { i: 0 });
            return true;
          },
        );
        assert.throws(
          () => fn(["a", "b", "c", "b"]),
          (err: unknown) => {
            const e = err as { detail?: unknown };
            assert.deepEqual(e.detail, { i: 1 });
            return true;
          },
        );
      }

      // Linear scaling sanity check at N = 5000
      const big = Array.from({ length: 5000 }, (_, k) => `id-${k}`);
      const t0 = performance.now();
      assert.equal(mod.distinctTri(big), 5000);
      assert.ok(performance.now() - t0 < 200, "distinctTri(5000) should run in linear time");
    },
  );
});

test("pairwise disjointness forall lowers to O(N+M) Set check and filtered antecedents fall back safely", async () => {
  const disjClause = "forall(i, 0 <= i && i < xs.length ==> forall(j, 0 <= j && j < ys.length ==> xs[i] !== ys[j]))";
  const filtClause = "forall(i, 0 <= i && i < xs.length && active[i] ==> forall(j, i < j && j < xs.length && active[j] ==> xs[i] !== xs[j]))";
  const fnDisj: RawFunction = {
    name: "disjoint",
    exported: true,
    typeParams: [],
    params: [{ name: "xs", tsType: "unknown[]" }, { name: "ys", tsType: "unknown[]" }],
    tsParams: [{ kind: "simple", binds: ["xs"] }, { kind: "simple", binds: ["ys"] }],
    requires: [disjClause],
  };
  const fnFilt: RawFunction = {
    name: "activeDistinct",
    exported: true,
    typeParams: [],
    params: [{ name: "xs", tsType: "string[]" }, { name: "active", tsType: "boolean[]" }],
    tsParams: [{ kind: "simple", binds: ["xs"] }, { kind: "simple", binds: ["active"] }],
    requires: [filtClause],
  };

  await inFixture(
    [
      `export function disjoint(xs: unknown[], ys: unknown[]): number {`,
      `  //@ requires ${disjClause}`,
      `  return xs.length + ys.length;`,
      `}`,
      `export function activeDistinct(xs: string[], active: boolean[]): number {`,
      `  //@ requires ${filtClause}`,
      `  return xs.length;`,
      `}`,
    ].join("\n") + "\n",
    async ({ core, guarded }) => {
      runGuard({ file: core, functions: [fnDisj, fnFilt] }, guarded, parseExpr);
      const emitted = readFileSync(guarded, "utf8");
      assert.match(emitted, /new Set<unknown>\(\)/);

      const mod = await import(`${pathToFileURL(guarded).href}?case=pairwise-disjoint`) as {
        disjoint(xs: unknown[], ys: unknown[]): number;
        activeDistinct(xs: string[], active: boolean[]): number;
      };

      assert.equal(mod.disjoint([], ["a"]), 1);
      assert.equal(mod.disjoint(["a"], []), 1);
      assert.equal(mod.disjoint(["a", "b"], ["c", "d"]), 4);
      // NaN !== NaN is true in JS
      assert.equal(mod.disjoint([Number.NaN], [Number.NaN]), 2);
      // Overlap reports smallest failing i
      assert.throws(
        () => mod.disjoint(["ok", "hit1", "hit2"], ["hit2", "hit1"]),
        (err: unknown) => {
          const e = err as { name?: string; clauseId?: string; detail?: unknown };
          assert.equal(e.name, "PreconditionError");
          assert.equal(e.clauseId, "disjoint#0");
          assert.deepEqual(e.detail, { i: 1 });
          return true;
        },
      );

      // Filtered antecedent must fall back to nested loop so inactive duplicates are allowed
      assert.equal(mod.activeDistinct(["dup", "dup", "ok"], [false, true, true]), 3);
      assert.throws(
        () => mod.activeDistinct(["dup", "dup", "ok"], [true, true, true]),
        (err: unknown) => {
          const e = err as { name?: string; detail?: unknown };
          assert.equal(e.name, "PreconditionError");
          assert.deepEqual(e.detail, { i: 0 });
          return true;
        },
      );
    },
  );
});
