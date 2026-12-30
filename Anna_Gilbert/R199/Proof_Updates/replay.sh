#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for module in GilbertRail GilbertSix GilbertCliqueCut R199Physical R199Simple R199Repaired R199Support R199Scalar R199Size GilbertCliqueField R199GraphSemantics R199ActualField R199Padding R199RawFinal; do
  lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
