#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
python exact_monodromy.py
python exact_monodromy_lipschitz.py
for module in SpiralJet SpiralCompact SpiralCertificate SpiralIntervalIdentity SpiralUniversalField SpiralScaling SpiralFiniteStep; do
  lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
