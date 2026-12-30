#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
: "${LEAN:?pinned Lean executable}"
: "${MATHLIB_LEAN_PATH:?pinned mathlib/package olean paths}"
out=$(mktemp -d);export LEAN_PATH="$out:$MATHLIB_LEAN_PATH"; cd lean
while read -r m; do "$LEAN" -j1 -o "$out/$m.olean" "$m.lean"; echo "$m EXIT=0"; done < ../order.txt
