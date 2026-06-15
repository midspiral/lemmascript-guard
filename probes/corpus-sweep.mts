// corpus-sweep.mts — regenerate the guard for every core across all README case studies
// and CATEGORIZE the clauses the guard cannot enforce (the `// UNENFORCED` barks).
//
// No seeds needed — this is the completeness/coverage audit, not the mutation probe.
// For each study it reads LemmaScript-files.txt (the canonical core list), runs `lsguard`
// on each core, and buckets every unenforceable clause by the reason lowering failed.
//
// Run from lemmascript-guard/: npx tsx probes/corpus-sweep.mts
import { execFileSync } from "node:child_process";
import { readFileSync, existsSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, resolve, join } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(here, "..", "..");           // /Users/namin/code/cas
const guardTs = resolve(here, "..", "src", "guard.ts");

const STUDIES = [
  "balanced-match-lemmascript", "charmchat", "clear-split-lemmascript", "collab-todo-lemmascript",
  "colorwheel-lemmascript", "equality-game-lemmascript", "eslint-plugin-with-lemmascript",
  "eventab-lemmascript", "github-star-checker-lemmascript", "guardians-lemmascript",
  "henri-lemmascript", "hono-lemmascript", "hono-rate-limiter-with-lemmascript",
  "infisical-lemmascript", "node-casbin-lemmascript", "opencode-lemmascript", "pi-lemmascript",
  "quorum-lemmascript", "quota-lemmascript", "rallly-lemmascript", "talktimer-lemmascript",
  "xyflow-lemmascript",
];

// reason → category
function categorize(reason: string): string {
  if (/membership/.test(reason)) return "in-membership (should be lowered now)";
  if (/no upper bound|no lower bound/.test(reason)) return "quantifier bound not recovered (affine)";
  if (/no bounding antecedent/.test(reason)) return "unbounded quantifier (no antecedent)";
  if (/unknown symbol/.test(reason)) return "ghost predicate / unknown symbol";
  if (/unsupported expression/.test(reason)) return "unsupported expression kind";
  return "other";
}

type Unenf = { study: string; file: string; fn: string; id: string; reason: string };
const unenforced: Unenf[] = [];
const perStudy: Record<string, { cores: number; clean: number; bark: number; empty: number; error: number }> = {};

function cores(study: string): string[] {
  const listing = join(root, study, "LemmaScript-files.txt");
  if (!existsSync(listing)) return [];
  return readFileSync(listing, "utf8").split("\n")
    .map((l) => l.trim()).filter((l) => l && !l.startsWith("#"))
    .map((l) => l.split(/\s+/)[0]);            // drop trailing flags (e.g. --isolate-assertions)
}

for (const study of STUDIES) {
  const st = perStudy[study] = { cores: 0, clean: 0, bark: 0, empty: 0, error: 0 };
  for (const rel of cores(study)) {
    const abs = join(root, study, rel);
    if (!existsSync(abs)) { st.error++; continue; }
    st.cores++;
    let stdout = "", stderr = "", status = 0;
    try {
      stdout = execFileSync("npx", ["tsx", guardTs, abs], { cwd: here, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, stdio: ["ignore", "pipe", "pipe"] });
    } catch (e: unknown) {
      const err = e as { stdout?: string; stderr?: string; status?: number };
      stdout = err.stdout ?? ""; stderr = err.stderr ?? ""; status = err.status ?? 1;
    }
    const barked = /GUARD INCOMPLETE/.test(stderr);
    if (/no exported functions/.test(stdout)) st.empty++;
    else if (barked) st.bark++;
    else if (status !== 0) { st.error++; console.error(`  ! ${study}/${rel} failed: ${(stderr || stdout).split("\n").slice(-3).join(" ").slice(0, 160)}`); continue; }
    else st.clean++;
    // parse the bark block: `    <fn> :: <id>  (<reason>)`
    for (const m of stderr.matchAll(/^\s+(\S+) :: (\S+)\s+\((.+)\)$/gm))
      unenforced.push({ study, file: rel, fn: m[1], id: m[2], reason: m[3] });
  }
}

// ── report ────────────────────────────────────────────────────────────────
const pad = (s: string, n: number) => (s.length > n ? s.slice(0, n - 1) + "…" : s.padEnd(n));

console.log(`\n══════ CORPUS GUARD-COMPLETENESS SWEEP — ${STUDIES.length} README case studies ══════\n`);
console.log(`  ${pad("study", 36)} ${pad("cores", 5)} ${pad("clean", 5)} ${pad("bark", 4)} ${pad("empty", 5)} error`);
let T = { cores: 0, clean: 0, bark: 0, empty: 0, error: 0 };
for (const study of STUDIES) {
  const s = perStudy[study];
  for (const k of Object.keys(T) as (keyof typeof T)[]) T[k] += s[k];
  const flag = s.bark ? " ✗" : "";
  console.log(`  ${pad(study, 36)} ${pad(String(s.cores), 5)} ${pad(String(s.clean), 5)} ${pad(String(s.bark), 4)} ${pad(String(s.empty), 5)} ${s.error}${flag}`);
}
console.log(`  ${pad("TOTAL", 36)} ${pad(String(T.cores), 5)} ${pad(String(T.clean), 5)} ${pad(String(T.bark), 4)} ${pad(String(T.empty), 5)} ${T.error}`);

const cats = [...new Set(unenforced.map((u) => categorize(u.reason)))];
console.log(`\n══════ ${unenforced.length} UNENFORCED clauses by CATEGORY ══════\n`);
for (const cat of cats.sort((a, b) => unenforced.filter((u) => categorize(u.reason) === b).length - unenforced.filter((u) => categorize(u.reason) === a).length)) {
  const items = unenforced.filter((u) => categorize(u.reason) === cat);
  console.log(`  ▸ ${cat}  —  ${items.length} clause(s) in ${new Set(items.map((i) => i.study)).size} stud(ies)`);
  for (const u of items) console.log(`      ${pad(`${u.study}/${u.file}`, 46)} ${pad(u.fn + " :: " + u.id, 28)} ${u.reason}`);
  console.log("");
}
