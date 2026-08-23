import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import test from "node:test";
import { output, withFixture } from "./helpers.js";

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const cli = path.join(repo, "dist", "guard.js");

test("the compiled CLI has concise usage and missing-file failures", () => {
  const noArgs = spawnSync(process.execPath, [cli], { cwd: repo, encoding: "utf8" });
  assert.equal(noArgs.status, 1);
  assert.match(output(noArgs), /usage: lemmascript-guard <file\.ts>/);

  const missing = spawnSync(process.execPath, [cli, "does-not-exist.ts"], { cwd: repo, encoding: "utf8" });
  assert.equal(missing.status, 1);
  assert.match(output(missing), /file not found:/);
});

test("a file with no exported verified boundary is skipped without an artifact", async () => {
  await withFixture({
    "hidden.ts": `function hidden(x: number): number {\n  //@ requires x >= 0\n  return x\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("hidden.ts");
    assert.equal(result.status, 0, output(result));
    assert.match(output(result), /no exported functions to guard/);
    assert.equal(fixture.exists("hidden.guarded.ts"), false);
  });
});

test("an unreachable predicate leaves an UNENFORCED marker and exits nonzero", async () => {
  await withFixture({
    "ghost.ts": `export function guardedByGhost(x: number): number {\n  //@ requires ghostOnly(x)\n  return x\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("ghost.ts");
    assert.equal(result.status, 1);
    assert.match(output(result), /GUARD INCOMPLETE/);
    assert.match(output(result), /unknown symbol 'ghostOnly'/);
    assert.equal(fixture.exists("ghost.guarded.ts"), true);
  });
});

test("a generic export is rejected instead of silently losing its type relationship", async () => {
  await withFixture({
    "generic.ts": `export function identity<T>(x: T): T {\n  //@ requires true\n  return x\n}\n`,
  }, async (fixture) => {
    const result = fixture.generate("generic.ts");
    assert.equal(result.status, 1);
    assert.match(output(result), /generic function signatures are not preservable in 0\.1/);
    assert.equal(fixture.exists("generic.guarded.ts"), true);
  });
});
