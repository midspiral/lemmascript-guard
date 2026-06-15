// typecheck-sweep.mts — the completeness check the generation sweep can't give: does each
// generated `.guarded.ts` actually TYPECHECK? `__core.X` resolution defers validity to the
// typecheck gate, so a drop-in can generate clean yet reference a ghost `__core.perm`.
//
// Runs each study's own `tsc --noEmit` (so it uses the repo's tsconfig) and reports only the
// errors in `*.guarded.ts` — isolating our output from the repo's pre-existing errors. Each
// study is capped by a timeout; big brownfield repos that exceed it are marked, not hung.
//
// Run from lemmascript-guard/: npx tsx probes/typecheck-sweep.mts
import { execFileSync } from "node:child_process";
import { readdirSync, statSync } from "node:fs";
import { join, resolve, relative } from "node:path";
import { fileURLToPath } from "node:url";

const root = resolve(fileURLToPath(import.meta.url), "..", "..", "..");
const STUDIES = [
  "balanced-match-lemmascript", "charmchat", "clear-split-lemmascript", "collab-todo-lemmascript",
  "colorwheel-lemmascript", "equality-game-lemmascript", "eslint-plugin-with-lemmascript",
  "eventab-lemmascript", "github-star-checker-lemmascript", "guardians-lemmascript",
  "henri-lemmascript", "hono-lemmascript", "hono-rate-limiter-with-lemmascript",
  "infisical-lemmascript", "node-casbin-lemmascript", "opencode-lemmascript", "pi-lemmascript",
  "quorum-lemmascript", "quota-lemmascript", "rallly-lemmascript", "talktimer-lemmascript",
  "xyflow-lemmascript",
];
const PER_STUDY_TIMEOUT = 45_000;

function guardedFiles(dir: string, acc: string[] = []): string[] {
  for (const e of readdirSync(dir)) {
    if (e === "node_modules" || e === ".git" || e === "dist") continue;
    const p = join(dir, e);
    const st = statSync(p);
    if (st.isDirectory()) guardedFiles(p, acc);
    else if (e.endsWith(".guarded.ts")) acc.push(p);
  }
  return acc;
}

function categorize(line: string): string {
  if (/TS2835/.test(line)) return "node16 import-extension";
  if (/TS2339|TS2551/.test(line) && /typeof import/.test(line)) return "unresolved predicate (ghost/cross-module)";
  if (/TS2556/.test(line)) return "rest-args spread";
  if (/TS6133/.test(line)) return "unused (cosmetic)";
  return "other";
}

const pad = (s: string, n: number) => (s.length > n ? s.slice(0, n - 1) + "…" : s.padEnd(n));
type Row = { study: string; files: number; status: string; errs: { file: string; cat: string; line: string }[] };
const rows: Row[] = [];

for (const study of STUDIES) {
  const dir = join(root, study);
  let files: string[] = [];
  try { files = guardedFiles(dir); } catch { /* no dir */ }
  if (files.length === 0) { rows.push({ study, files: 0, status: "—", errs: [] }); continue; }

  let out = "";
  try {
    execFileSync("npx", ["tsc", "--noEmit"], { cwd: dir, encoding: "utf8", timeout: PER_STUDY_TIMEOUT, maxBuffer: 64 * 1024 * 1024, stdio: ["ignore", "pipe", "pipe"] });
  } catch (e: unknown) {
    const err = e as { stdout?: string; stderr?: string; killed?: boolean; signal?: string };
    if (err.killed || err.signal === "SIGTERM") { rows.push({ study, files: files.length, status: `timeout (>${PER_STUDY_TIMEOUT / 1000}s)`, errs: [] }); continue; }
    out = (err.stdout ?? "") + (err.stderr ?? "");
  }
  if (/This is not the tsc command|command not found|tsc: not found/.test(out)) { rows.push({ study, files: files.length, status: "no tsc", errs: [] }); continue; }

  const errs = out.split("\n").filter((l) => /\.guarded\.ts\(/.test(l)).map((l) => {
    const m = l.match(/^(.*?\.guarded\.ts)/);
    return { file: m ? relative(dir, resolve(dir, m[1])) : "?", cat: categorize(l), line: l.trim() };
  });
  rows.push({ study, files: files.length, status: errs.length ? `${errs.length} err` : "✓ clean", errs });
}

// ── report ──────────────────────────────────────────────────────────────────
console.log(`\n══════ TYPECHECK SWEEP — do the generated drop-ins typecheck? ══════\n`);
console.log(`  ${pad("study", 36)} ${pad("guarded files", 13)} status`);
for (const r of rows) console.log(`  ${pad(r.study, 36)} ${pad(String(r.files), 13)} ${r.status}`);

const allErrs = rows.flatMap((r) => r.errs.map((e) => ({ ...e, study: r.study })));
const cats = [...new Set(allErrs.map((e) => e.cat))].sort((a, b) => allErrs.filter((e) => e.cat === b).length - allErrs.filter((e) => e.cat === a).length);
console.log(`\n══════ ${allErrs.length} guarded-file type errors by CATEGORY ══════\n`);
for (const cat of cats) {
  const items = allErrs.filter((e) => e.cat === cat);
  console.log(`  ▸ ${cat} — ${items.length} (${new Set(items.map((i) => i.study)).size} stud.)`);
  for (const e of [...new Map(items.map((i) => [i.study + i.file, i])).values()]) console.log(`      ${pad(e.study, 22)} ${e.line.slice(0, 110)}`);
  console.log("");
}
