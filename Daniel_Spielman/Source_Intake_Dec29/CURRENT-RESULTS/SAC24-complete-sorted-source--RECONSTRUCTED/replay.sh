#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set the pinned lean binary absolute path}"
: "${MATHLIB_LEAN_PATH:?Set pinned Mathlib dependency search path}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$MATHLIB_LEAN_PATH"
"$LEAN_BIN" --version
while read -r m; do
  [[ -z "$m" ]] && continue
  "$LEAN_BIN" -j1 -o "$build/$m.olean" "source/$m.lean"
  echo "EXIT0 $m"
done < source/modules.txt
