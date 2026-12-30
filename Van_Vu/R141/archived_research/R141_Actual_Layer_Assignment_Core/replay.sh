#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$(pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
(cd ../R141_Arbitrary_Convex_Random_Polytope_CLT_Recovered/lean
 for m in GeometryCore ConvexSets SlicingAndSeparation; do
   lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
   leanchecker "$m"
   echo "PASS existing dependency $m"
 done)
export LEAN_PATH="$build:$base/lean:$base/../Rebuilt_R140/lean"
cd lean
for name in Assignment LayerSum Weighted Audit; do
 lean -DwarningAsError=true -o "$name.olean" "$name.lean"
 leanchecker "$name"
 echo "PASS strict compiler and independent kernel: $name"
done
