#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?pinned lean}" "${MATHLIB_LEAN_PATH:?pinned mathlib path}"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$MATHLIB_LEAN_PATH"
while read -r m; do
 "$LEAN" -j1 -o "$work/$m.olean" "src/$m.lean" >"$work/$m.log" 2>&1 || { cat "$work/$m.log"; exit 1; }
 if grep -Eq 'sorryAx|uses .sorry.|error:' "$work/$m.log"; then cat "$work/$m.log"; exit 1; fi
 echo "$m EXIT0"; grep 'depends on axioms' "$work/$m.log" || true
done <ORDER.txt
