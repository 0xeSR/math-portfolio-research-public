#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for module in GilbertRail GilbertSix GilbertPlanarGadget GilbertPortCompiler GilbertFacialWords GilbertPlanarRotation; do
  lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
