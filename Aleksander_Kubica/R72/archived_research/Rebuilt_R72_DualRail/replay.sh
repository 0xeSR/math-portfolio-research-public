#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version > verification/lean-version.txt
cd lean
mods=(Channel Repair Twirl Masks Bell BellBound BellQuadratic Fidelity Antidegrade)
: > ../verification/strict.log; : > ../verification/kernel.log
for m in "${mods[@]}"; do
 echo "=== $m ===" >> ../verification/strict.log
 lean -DwarningAsError=true -o "$m.olean" "$m.lean" >> ../verification/strict.log 2>&1
 echo "PASS $m" >> ../verification/strict.log
 echo "=== $m ===" >> ../verification/kernel.log
 leanchecker -v "$m" >> ../verification/kernel.log 2>&1
 echo "PASS $m" >> ../verification/kernel.log
done
lean -DwarningAsError=true Audit.lean > ../verification/axiom-audit.log 2>&1
