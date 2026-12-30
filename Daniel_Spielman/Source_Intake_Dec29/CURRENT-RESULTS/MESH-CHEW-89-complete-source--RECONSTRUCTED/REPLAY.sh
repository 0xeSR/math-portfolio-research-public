#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN:?Set LEAN to the pinned Lean 4.29.0-rc4 executable}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to pinned Mathlib compiled path}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$ROOT"/Chew*.lean "$TMP/"
cd "$TMP"
export LEAN_PATH=".:$MATHLIB_LEAN_PATH"
for f in ChewPacking ChewSource ChewThreshold; do
  "$LEAN" -o "$f.olean" "$f.lean"
done
