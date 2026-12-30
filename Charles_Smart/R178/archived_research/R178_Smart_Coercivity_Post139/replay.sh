#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dep="${SMART_FINS_DEP:-/tmp/lean_smart_q7_finsler.grb0gp}"
export LEAN_PATH="$PWD:$(realpath ../R178_Smart_SupConvolution_Post139):$dep"
lean -t 0 -DwarningAsError=true -o SmartCoercivity.olean SmartCoercivity.lean >strict.log 2>&1
leanchecker SmartCoercivity >kernel.log 2>&1
! grep -q sorryAx strict.log
sha256sum -c SHA256SUMS
