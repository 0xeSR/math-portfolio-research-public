#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
: "${LEAN:?pinned Lean 4.29.0-rc4 binary}"
: "${MATHLIB_LEAN_PATH:?pinned mathlib 294b7c26a7cac74c34b43ddace82c85ebff331b1 cache}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$MATHLIB_LEAN_PATH"
while IFS= read -r m; do "$LEAN" -j1 -o "$build/$m.olean" "lean/$m.lean"; echo "$m EXIT0"; done < order.txt
