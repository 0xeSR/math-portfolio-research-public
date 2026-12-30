#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN:?Set LEAN to the pinned executable}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$ROOT"/*.lean "$TMP/"
cd "$TMP"
export LEAN_PATH=".:$MATHLIB_LEAN_PATH"
for f in ChewPacking ChewSource RuppertPacking RuppertGeometry RuppertRound RuppertEndpoint; do
  "$LEAN" -j1 -o "$f.olean" "$f.lean"
done
