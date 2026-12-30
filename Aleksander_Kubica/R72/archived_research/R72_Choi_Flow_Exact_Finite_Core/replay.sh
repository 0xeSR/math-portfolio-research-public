#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE_SHA256SUMS
sha256sum -c DEPENDENCY_SHA256SUMS
lean --version
dep=../R72_Syndrome_LP_Exact/lean
(cd "$dep"; export LEAN_PATH=. ; for f in SyndromeLP DeficitCover IncidenceDual; do lean -DwarningAsError=true -o "$f.olean" "$f.lean"; leanchecker "$f"; done)
echo "PRIOR DEPENDENCY PASS: NOT RECOUNTED"
export LEAN_PATH="lean:$dep"
for f in ChoiGram PartialBudget ActualReference Aggregate SiteBudget WeakInterpolation LocalBalance ClassCoupling; do
  lean -DwarningAsError=true -o "lean/$f.olean" "lean/$f.lean"
  leanchecker "$f"
  echo "STRICT + INDEPENDENT KERNEL PASS $f"
done
lean -DwarningAsError=true verification/Audit.lean
