#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for m in GilbertIntervalCharge GilbertQ7Graph GilbertQ7Fit GilbertQ3 GilbertIntervalConnection GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination GilbertWalkMetric GilbertWidthGraphRepair GilbertIntegerRepair GilbertOptimalRepair GilbertDPBacktrack GilbertTraceGraph GilbertReturnedRepair GilbertTreeCompiler GilbertBagCompiler GilbertTreeToPlan GilbertExecutableRepair GilbertCachedDP GilbertCachedRepair GilbertDPSize GilbertDPWork; do
  lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
  echo "PASS strict and independent kernel $m"
done
