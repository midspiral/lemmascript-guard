import { spawnSync, type SpawnSyncReturns } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import * as path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const cli = path.join(repo, "dist", "guard.js");
const tsc = fileURLToPath(import.meta.resolve("typescript/bin/tsc"));
let importNonce = 0;

export interface Fixture {
  dir: string;
  file(relative: string): string;
  exists(relative: string): boolean;
  generate(relative: string): SpawnSyncReturns<string>;
  importGenerated<T>(relative: string): Promise<T>;
  typecheck(...relative: string[]): SpawnSyncReturns<string>;
}

export async function withFixture<T>(files: Record<string, string>, run: (fixture: Fixture) => Promise<T>): Promise<T> {
  const dir = mkdtempSync(path.join(tmpdir(), "lemmascript-guard-test-"));
  for (const [relative, source] of Object.entries(files)) {
    const destination = path.join(dir, relative);
    mkdirSync(path.dirname(destination), { recursive: true });
    writeFileSync(destination, source);
  }

  const fixture: Fixture = {
    dir,
    file: (relative) => path.join(dir, relative),
    exists: (relative) => existsSync(path.join(dir, relative)),
    generate: (relative) => spawnSync(process.execPath, [cli, path.join(dir, relative)], {
      cwd: dir,
      encoding: "utf8",
    }),
    importGenerated: async <M>(relative: string): Promise<M> => {
      const url = `${pathToFileURL(path.join(dir, relative)).href}?test=${importNonce++}`;
      return await import(url) as M;
    },
    typecheck: (...relative) => spawnSync(process.execPath, [
      tsc,
      "--noEmit",
      "--strict",
      "--target", "ES2022",
      "--module", "Node16",
      "--moduleResolution", "Node16",
      "--skipLibCheck",
      "--noUnusedLocals",
      "--noUnusedParameters",
      ...relative.map((name) => path.join(dir, name)),
    ], { cwd: dir, encoding: "utf8" }),
  };

  try {
    return await run(fixture);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function output(result: SpawnSyncReturns<string>): string {
  return `${result.stdout ?? ""}${result.stderr ?? ""}`;
}
