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
