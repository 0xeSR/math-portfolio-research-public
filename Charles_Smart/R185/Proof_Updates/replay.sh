#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for module in SmartQ14Algebra R185SternCDF_Existence R185SternCurveBridge R185FareyTangent; do
  lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
