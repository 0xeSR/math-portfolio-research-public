#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$(realpath ../R141_Probability_Recovered_Post139):$(realpath ../R141_Localization_Moments_Post139)"
lean -t 0 -DwarningAsError=true -o R141CapSupport.olean R141CapSupport.lean >support.strict.log 2>&1
leanchecker R141CapSupport >support.kernel.log 2>&1
! grep -q sorryAx support.strict.log
sha256sum -c SHA256SUMS
