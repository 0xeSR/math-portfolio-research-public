#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$(realpath ../R141_Probability_Recovered_Post139):$(realpath ../R141_Localization_Moments_Post139):$(realpath ../R141_Cap_Support_Post139):$(realpath ../R141_Determinant_Post139)"
lean -t 0 -DwarningAsError=true -o R141PoissonSeries.olean R141PoissonSeries.lean >strict.log 2>&1
leanchecker R141PoissonSeries >kernel.log 2>&1
! grep -q sorryAx strict.log
# Proof success and exact byte identity are separate. See determinant
# reproducibility note for a known premise-selection metadata difference.
sha256sum -c SHA256SUMS
