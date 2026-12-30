#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dep="${SMART_FINS_DEP:-/tmp/lean_smart_q7_finsler.grb0gp}"
export LEAN_PATH="$PWD:$(realpath ../R178_Smart_SupConvolution_Post139):$(realpath ../R178_Smart_Coercivity_Post139):$(realpath ../R178_Smart_Subgradient_Post139):$(realpath ../R178_Smart_LiftedTouch_Post139):$(realpath ../R178_Smart_JetAssembly_Post139):$(realpath ../R178_Smart_CompactBridge_Post139):$dep"
for triple in 'SmartWedgeHessian strict kernel' 'SmartCovarianceBlock covariance.strict covariance.kernel' 'SmartWedgeTrace trace.strict trace.kernel'; do
 read -r mod strict kernel <<< "$triple"
 lean -t 0 -DwarningAsError=true -o "$mod.olean" "$mod.lean" >"$strict.log" 2>&1
 leanchecker "$mod" >"$kernel.log" 2>&1
done
! grep -q sorryAx *strict.log
sha256sum -c SHA256SUMS
