#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for module in GilbertRail Q2Principal Q5Signed Q5Truncated GilbertZeroTrailFinal; do
  lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done

lean -t 0 -DwarningAsError=true -o GreedyFamily.olean GreedyFamily.lean
leanchecker GreedyFamily
lean -t 0 -DwarningAsError=true PrincipalAxioms.lean
python q5_constant_signed_greedy.py --max-k 15 --exhaustive-max 6
