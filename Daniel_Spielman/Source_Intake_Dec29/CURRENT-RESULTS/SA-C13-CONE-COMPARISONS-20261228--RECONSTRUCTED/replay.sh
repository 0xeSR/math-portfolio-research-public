#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?pinned Lean executable}"
: "${MATHLIB_LEAN_PATH:?pinned Mathlib and package olean paths}"
B=$(mktemp -d);trap 'rm -rf "$B"' EXIT
export LEAN_PATH="$B:$MATHLIB_LEAN_PATH"
cd lean
while read -r m; do
 "$LEAN" -j1 -o "$B/$m.olean" "$m.lean"
 echo "$m EXIT 0"
done < ../REPLAY-ORDER.txt
