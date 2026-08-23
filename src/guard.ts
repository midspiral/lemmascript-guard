#!/usr/bin/env node
// lemmascript-guard — generate a runtime-contract drop-in `<file>.guarded.ts`
// from a verified LemmaScript core.

import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import * as path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { runGuard } from "./guard-command.js";
import type { ParseExpr, RawModule } from "./rawir.js";

interface LemmaScriptRuntime {
  lscPath: string;
  parserSpecifier: string;
}

function fail(message: string): never {
  console.error(message);
  process.exit(1);
}

function installedRuntime(): LemmaScriptRuntime {
  try {
    return {
      lscPath: fileURLToPath(import.meta.resolve("lemmascript/tools/dist/lsc.js")),
      parserSpecifier: import.meta.resolve("lemmascript/tools/dist/specparser.js"),
    };
  } catch {
    return fail("LemmaScript is not installed — install lemmascript alongside lemmascript-guard");
  }
}

function checkoutRuntime(root: string): LemmaScriptRuntime {
  const absRoot = path.resolve(root);
  const lscPath = path.join(absRoot, "tools", "dist", "lsc.js");
  const parserPath = path.join(absRoot, "tools", "dist", "specparser.js");
  if (!existsSync(lscPath) || !existsSync(parserPath)) {
    return fail(`built LemmaScript not found at ${absRoot} — run npm run build there`);
  }
  return { lscPath, parserSpecifier: pathToFileURL(parserPath).href };
}

const file = process.argv[2];
if (!file) fail("usage: lemmascript-guard <file.ts>");

const abs = path.resolve(file);
if (!existsSync(abs)) fail(`file not found: ${abs}`);

const runtime = process.env.LEMMASCRIPT
  ? checkoutRuntime(process.env.LEMMASCRIPT)
  : installedRuntime();

let parseExpr: ParseExpr;
try {
  const parser = await import(runtime.parserSpecifier) as { parseExpr?: ParseExpr };
  if (typeof parser.parseExpr !== "function") fail("installed LemmaScript does not export parseExpr");
  parseExpr = parser.parseExpr;
} catch (error) {
  const detail = error instanceof Error ? error.message : String(error);
  fail(`could not load the LemmaScript spec parser: ${detail}`);
}

let raw: RawModule;
try {
  const json = execFileSync(process.execPath, [runtime.lscPath, "extract", abs], {
    encoding: "utf8",
    maxBuffer: 256 * 1024 * 1024,
  });
  raw = JSON.parse(json) as RawModule;
} catch (error) {
  const detail = error instanceof Error ? error.message : String(error);
  fail(`LemmaScript extraction failed: ${detail}`);
}

const outPath = path.join(path.dirname(abs), `${path.basename(abs, ".ts")}.guarded.ts`);
runGuard(raw, outPath, parseExpr);
