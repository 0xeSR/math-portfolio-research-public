#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?Set LEAN to the pinned Lean executable}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the pinned compiled mathlib and package paths}"
BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT
export LEAN_PATH="$BUILD:$MATHLIB_LEAN_PATH"
while IFS= read -r m; do
  "$LEAN" -j1 -o "$BUILD/$m.olean" "src/$m.lean"
  echo "$m EXIT0"
done < ORDER.txt
