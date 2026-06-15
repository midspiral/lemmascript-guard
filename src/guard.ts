#!/usr/bin/env -S npx tsx
// lsguard — generate a runtime-contract drop-in `<file>.guarded.ts` from a verified
// LemmaScript core. Standalone front-end to the emitter (guard-command.ts): the Raw IR
// comes from the sibling LemmaScript's public `lsc extract` CLI. The emitter additionally
// reads the source's import/export surface with ts-morph (the IR is verification-pruned and
// can't supply it). LemmaScript is expected as a sibling checkout (or $LEMMASCRIPT).

import { execFileSync } from "child_process";
import { existsSync } from "fs";
import * as path from "path";
import { fileURLToPath } from "url";
import { runGuard } from "./guard-command.js";
import type { RawModule } from "../../LemmaScript/tools/src/rawir.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const LS = process.env.LEMMASCRIPT ?? path.resolve(here, "../../LemmaScript");
const LSC = path.join(LS, "tools", "src", "lsc.ts");

const file = process.argv[2];
if (!file) { console.error("usage: lsguard <file.ts>"); process.exit(1); }
const abs = path.resolve(file);
if (!existsSync(abs)) { console.error(`file not found: ${abs}`); process.exit(1); }
if (!existsSync(LSC)) { console.error(`LemmaScript not found at ${LS} — set LEMMASCRIPT=<path>`); process.exit(1); }

// Raw IR via LemmaScript's public extract command (JSON on stdout).
const json = execFileSync("npx", ["--prefix", path.join(LS, "tools"), "tsx", LSC, "extract", abs],
  { encoding: "utf8", maxBuffer: 256 * 1024 * 1024 });
const raw = JSON.parse(json) as RawModule;

const outPath = path.join(path.dirname(abs), `${path.basename(abs, ".ts")}.guarded.ts`);
runGuard(raw, outPath);
