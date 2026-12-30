#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
for m in R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141PoissonCovariance R141Stein R141SteinMain R141Polar R141Packing R141PolarMain R141WeightedNorm R141Dyadic R141SliceMain R141CapNet R141ScaleCount R141Gram R141HullLocalization R141TransferMain; do
 lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1
 leanchecker "$m" > "$m.kernel.log" 2>&1
done
sha256sum -c SHA256SUMS
