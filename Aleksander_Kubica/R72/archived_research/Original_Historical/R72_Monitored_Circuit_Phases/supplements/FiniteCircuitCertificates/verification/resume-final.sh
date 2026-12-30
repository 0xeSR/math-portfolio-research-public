#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)";log="$root/verification"
cd "${RESEARCH_LEAN_ENV:?Pinned shared Lean project required}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
git -C .lake/packages/mathlib diff --quiet HEAD
# Initial strict+kernel commands succeeded for QubitTagGram,
# SparseGramCorrectness and all 36 TagMask modules by the sequential
# set -euo pipefail replay reaching AllQubitTagMasks. The aggregate's
# associativity-only elaboration mismatch was fixed, failed tail preserved.
for module in AllQubitTagMasks PairExpansion ShardExpansion TagScalarBounds V8ScalarBounds;do
  lake env lean -j1 -DwarningAsError=true --root="$root/lean" -o ".lake/build/lib/lean/$module.olean" "$root/lean/$module.lean" 2>&1 | tee -a "$log/axiom-audit.log" "$log/replay-summary.log"
  lake env leanchecker -v "$module" 2>&1 | tee -a "$log/kernel-replay.log" "$log/replay-summary.log"
  echo "$module strict=0 kernel=0" >> "$log/final-resume-success.log"
done
python3 "$log/check_final_audit.py" | tee -a "$log/replay-summary.log"
