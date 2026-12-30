#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE_SHA256SUMS
lean --version
export LEAN_PATH=lean
for f in SyndromeLP DeficitCover IncidenceDual LogicalCover; do
  lean -DwarningAsError=true -o "lean/$f.olean" "lean/$f.lean"
  leanchecker "$f"
  echo "STRICT + INDEPENDENT KERNEL PASS $f"
done
lean -DwarningAsError=true verification/Audit.lean
