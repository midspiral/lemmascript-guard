import assert from "node:assert/strict";
import test from "node:test";
import { output, withFixture } from "./helpers.js";

interface GuardFailure {
  name?: string;
  clauseId?: string;
  args?: unknown[];
  detail?: unknown;
}

function hasClause(id: string): (error: unknown) => boolean {
  return (error: unknown) => {
    const failure = error as GuardFailure;
    assert.equal(failure.name, "PreconditionError");
    assert.equal(failure.clauseId, id);
    return true;
  };
}

test("generated guards preserve clause order and delegate only in contract", async () => {
  await withFixture({
    "core.ts": `export function at(xs: number[], i: number): number {\n  //@ requires i >= 0\n  //@ requires i < xs.length\n  return xs[i]\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("core.ts");
    assert.equal(result.status, 0, output(result));

    const generated = await fixture.importGenerated<{
      at(xs: number[], i: number): number;
      can: { at(xs: number[], i: number): boolean };
    }>("core.guarded.ts");

    assert.equal(generated.can.at([7], 0), true);
    assert.equal(generated.at([7], 0), 7);
    assert.equal(generated.can.at([7], -1), false);
    let diagnostic: GuardFailure | undefined;
    try {
      generated.at([7], -1);
    } catch (error) {
      diagnostic = error as GuardFailure;
    }
    assert.equal(diagnostic?.clauseId, "at#0");
    assert.deepEqual(diagnostic?.args, [[7], -1]);
    assert.equal(Object.keys(diagnostic ?? {}).includes("args"), false);
    assert.equal(Object.keys(diagnostic ?? {}).includes("detail"), false);
    assert.doesNotMatch(JSON.stringify(diagnostic), /\[7\]/);
    assert.equal(generated.can.at([7], 1), false);
    assert.throws(() => generated.at([7], 1), hasClause("at#1"));

    const checked = fixture.typecheck("core.ts", "core.guarded.ts");
    assert.equal(checked.status, 0, output(checked));
  });
});

test("same-module and aliased cross-module predicates remain runtime reachable", async () => {
  await withFixture({
    "helper.ts": `export function positive(x: number): boolean { return x > 0 }\n`,
    "core.ts": `import { positive as importedPositive } from "./helper.js"\n\nexport function localPositive(x: number): boolean { return x > 0 }\n\nexport function doublePositive(x: number): number {\n  //@ requires localPositive(x)\n  //@ requires importedPositive(x)\n  return importedPositive(x) ? x * 2 : x * 2\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("core.ts");
    assert.equal(result.status, 0, output(result));

    const generated = await fixture.importGenerated<{
      doublePositive(x: number): number;
      can: { doublePositive(x: number): boolean };
    }>("core.guarded.ts");
    assert.equal(generated.doublePositive(3), 6);
    assert.equal(generated.can.doublePositive(0), false);
    assert.throws(() => generated.doublePositive(0), hasClause("doublePositive#0"));

    const checked = fixture.typecheck("helper.ts", "core.ts", "core.guarded.ts");
    assert.equal(checked.status, 0, output(checked));
  });
});

test("destructured, default, and rest parameters feed the same runtime checks", async () => {
  await withFixture({
    "core.ts": `export function weighted(\n  { base, bonus = 1 }: { base: number; bonus?: number },\n  scale = 2,\n  ...extras: number[]\n): number {\n  //@ requires base >= 0\n  //@ requires bonus >= 0\n  //@ requires scale > 0\n  //@ requires forall(i: nat, i < extras.length ==> extras[i] >= 0)\n  return (base + bonus + extras.reduce((n, x) => n + x, 0)) * scale\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("core.ts");
    assert.equal(result.status, 0, output(result));

    const generated = await fixture.importGenerated<{
      weighted(input: { base: number; bonus?: number }, scale?: number, ...extras: number[]): number;
      can: { weighted(input: { base: number; bonus?: number }, scale?: number, ...extras: number[]): boolean };
    }>("core.guarded.ts");
    assert.equal(generated.can.weighted({ base: 3 }), true);
    assert.equal(generated.weighted({ base: 3 }), 8);
    assert.equal(generated.can.weighted({ base: 3 }, 2, 4, -1), false);
    assert.throws(() => generated.weighted({ base: 3 }, 2, 4, -1), hasClause("weighted#3"));

    const checked = fixture.typecheck("core.ts", "core.guarded.ts");
    assert.equal(checked.status, 0, output(checked));
  });
});

test("membership and perm lower to executable container checks", async () => {
  await withFixture({
    "core.ts": `export function member(x: number, xs: number[]): number {\n  //@ requires x in xs\n  return xs.includes(x) ? x : x\n}\n\nexport function ownKey(k: string, values: Record<string, number>): number {\n  //@ requires k in values\n  return Object.prototype.hasOwnProperty.call(values, k) ? values[k] : 0\n}\n\nexport function reorder(before: number[], after: number[]): number[] {\n  //@ requires perm(before, after)\n  return before.length === after.length ? after : after\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("core.ts");
    assert.equal(result.status, 0, output(result));

    const generated = await fixture.importGenerated<{
      member(x: number, xs: number[]): number;
      ownKey(k: string, values: Record<string, number>): number;
      reorder(before: number[], after: number[]): number[];
      can: {
        member(x: number, xs: number[]): boolean;
        ownKey(k: string, values: Record<string, number>): boolean;
        reorder(before: number[], after: number[]): boolean;
      };
    }>("core.guarded.ts");
    assert.equal(generated.member(2, [1, 2]), 2);
    assert.equal(generated.can.member(3, [1, 2]), false);
    assert.equal(generated.ownKey("present", { present: 4 }), 4);
    assert.equal(generated.can.ownKey("toString", {}), false);
    assert.deepEqual(generated.reorder([1, 2, 1], [2, 1, 1]), [2, 1, 1]);
    assert.equal(generated.can.reorder([1, 2], [1, 1]), false);

    const checked = fixture.typecheck("core.ts", "core.guarded.ts");
    assert.equal(checked.status, 0, output(checked));
  });
});
