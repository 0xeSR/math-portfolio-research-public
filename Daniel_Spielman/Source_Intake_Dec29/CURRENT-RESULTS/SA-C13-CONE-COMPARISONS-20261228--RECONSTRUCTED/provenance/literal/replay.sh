#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?provide absolute pinned Lean executable}"
: "${MATHLIB_LEAN_PATH:?provide mathlib/package cached olean search path}"
out="$(mktemp -d)"
export LEAN_PATH="$out:$MATHLIB_LEAN_PATH"
while read -r m; do
  "$LEAN" -j1 -o "$out/$m.olean" "lean/$m.lean"
  echo "$m EXIT=0"
done < REPLAY-ORDER.txt
