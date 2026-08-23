/**
 * surface.ts — the module's import + export *surface*, read straight from the source.
 *
 * The Raw IR can't supply this. In brownfield mode (any `//@ verify` in the file) `extract`
 * prunes to the verified slice + its transitive deps: it carries no imports at all, and drops
 * any unverified spec-helper export. But the guard needs the *full* surface to classify each
 * symbol in a `//@ requires` — `__core.X` (a same-module export), a named import (cross-module),
 * or a genuine ghost (neither → skip + bark). So lemmascript-guard reads it itself, with ts-morph.
 *
 * Pure syntax: no type-checker, no sibling-file resolution. Just the import/export declarations.
 */
import { Project } from "ts-morph";

export type ImportRef =
  | { kind: "named"; imported: string; module: string; typeOnly: boolean }
  | { kind: "namespace"; module: string; typeOnly: boolean }
  | { kind: "default"; module: string; typeOnly: boolean };

export interface Surface {
  imports: Map<string, ImportRef>;   // local binding → how it is imported
  exports: Set<string>;              // names this module exports (value or type)
}

export function surface(file: string): Surface {
  const sf = new Project({ skipAddingFilesFromTsConfig: true, skipFileDependencyResolution: true })
    .addSourceFileAtPath(file);

  const imports = new Map<string, ImportRef>();
  for (const id of sf.getImportDeclarations()) {
    const module = id.getModuleSpecifierValue();
    const typeOnly = id.isTypeOnly();
    const def = id.getDefaultImport();
    if (def) imports.set(def.getText(), { kind: "default", module, typeOnly });
    const ns = id.getNamespaceImport();
    if (ns) imports.set(ns.getText(), { kind: "namespace", module, typeOnly });
    for (const ni of id.getNamedImports()) {
      const imported = ni.getName();
      const local = ni.getAliasNode()?.getText() ?? imported;
      imports.set(local, { kind: "named", imported, module, typeOnly: typeOnly || ni.isTypeOnly() });
    }
  }

  const exports = new Set<string>();
  const add = (n: string | undefined) => { if (n) exports.add(n); };
  for (const f of sf.getFunctions()) if (f.isExported()) add(f.getName());
  for (const v of sf.getVariableStatements()) if (v.isExported()) for (const d of v.getDeclarations()) add(d.getName());
  for (const c of sf.getClasses()) if (c.isExported()) add(c.getName());
  for (const e of sf.getEnums()) if (e.isExported()) add(e.getName());
  for (const t of sf.getTypeAliases()) if (t.isExported()) add(t.getName());
  for (const i of sf.getInterfaces()) if (i.isExported()) add(i.getName());
  for (const ed of sf.getExportDeclarations())
    for (const es of ed.getNamedExports()) add((es.getAliasNode() ?? es.getNameNode()).getText());

  return { imports, exports };
}

// The drop-in sits beside the core and is consumed under NodeNext, so every relative specifier
// needs an explicit `.js` (matching the `__core` import). Bare package specifiers stay as-is.
export function normSpec(spec: string): string {
  if (!spec.startsWith(".")) return spec;
  if (spec.endsWith(".ts")) return spec.slice(0, -3) + ".js";
  if (spec.endsWith(".js")) return spec;
  return spec + ".js";
}
