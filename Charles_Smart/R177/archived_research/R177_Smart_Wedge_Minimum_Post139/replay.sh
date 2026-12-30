#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dep="${SMART_FINS_DEP:-/tmp/lean_smart_q7_finsler.grb0gp}"
scale="${SMART_SCALE_DEP:-/tmp/lean_smart_q5_scaling.mxgLXg}"
export LEAN_PATH="$PWD:$(realpath ../R178_Smart_SupConvolution_Post139):$(realpath ../R178_Smart_Coercivity_Post139):$(realpath ../R178_Smart_Subgradient_Post139):$(realpath ../R178_Smart_LiftedTouch_Post139):$(realpath ../R178_Smart_JetAssembly_Post139):$(realpath ../R178_Smart_CompactBridge_Post139):$(realpath ../R177_Smart_Wedge_Hessian_Post139):$(realpath ../R177_Smart_Common_Matrix_Post139):$(realpath ../R177_Smart_Trace_Compensation_Post139):$(realpath ../R177_Smart_Matrix_Limit_Post139):$(realpath ../R177_Smart_CIL_Error_Post139):$(realpath ../R177_Smart_Covariance_Realization_Post139):$(realpath ../R177_Smart_Ortho_Complement_Post139):$(realpath ../R177_Smart_CIL_Assembly_Post139):$(realpath ../R177_Smart_Symmetric_CommonTrace_Correction_Post139):$(realpath ../R177_Smart_Operator_Jets_Compact_Post139):$(realpath ../R177_Smart_Spectral_Selector_Post139):$(realpath ../R177_Smart_Complete_Field_Jets_Post139):$dep:$scale"
lean -t 0 -DwarningAsError=true -o SmartWedgeMinimum.olean SmartWedgeMinimum.lean >strict.log 2>&1
leanchecker SmartWedgeMinimum >kernel.log 2>&1
! grep -q sorryAx strict.log
sha256sum -c SHA256SUMS
