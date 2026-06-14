#!/usr/bin/env bash
# Regenerate guarded drop-ins for the `//@ guarded` subset of a project's
# LemmaScript-files.txt. Run from the project directory:
#
#   ../lemmascript-guard/check-guarded.sh
#
# Regeneration only — the drift gate is the consumer's CI step, like `.dfy.gen`:
#   git diff --exit-code -- '*.guarded.ts'
set -e

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
GUARD="npx --prefix $SCRIPT_DIR tsx $SCRIPT_DIR/src/guard.ts"

[ -f LemmaScript-files.txt ] || { echo "no LemmaScript-files.txt in $(pwd)"; exit 1; }

while IFS= read -r line || [ -n "$line" ]; do
  f="${line%% *}"
  [ -n "$f" ] || continue
  grep -q '//@ guarded' "$f" 2>/dev/null || continue
  echo "=== guard $f ==="
  $GUARD "$f"
done < LemmaScript-files.txt
