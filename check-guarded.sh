#!/usr/bin/env bash
# Regenerate guarded drop-ins for the `//@ guarded` subset of a project's
# LemmaScript-files.txt. Run from the project directory:
#
#   ./node_modules/lemmascript-guard/check-guarded.sh
#
# Regeneration only — the drift gate is the consumer's CI step, like `.dfy.gen`:
#   git diff --exit-code -- '*.guarded.ts'
set -e

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
GUARD="$SCRIPT_DIR/dist/guard.js"

[ -f "$GUARD" ] || { echo "lemmascript-guard is not built at $GUARD"; exit 1; }

[ -f LemmaScript-files.txt ] || { echo "no LemmaScript-files.txt in $(pwd)"; exit 1; }

while IFS= read -r line || [ -n "$line" ]; do
  f="${line%% *}"
  [ -n "$f" ] || continue
  grep -q '//@ guarded' "$f" 2>/dev/null || continue
  echo "=== guard $f ==="
  node "$GUARD" "$f"
done < LemmaScript-files.txt
