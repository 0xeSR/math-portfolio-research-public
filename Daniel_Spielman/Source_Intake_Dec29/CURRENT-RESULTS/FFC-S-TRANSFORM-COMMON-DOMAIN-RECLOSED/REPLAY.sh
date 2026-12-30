#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${MATHLIB_LEAN_PATH:-}" || -z "${LEAN:-}" ]]; then
  root="$(pwd)"
  while [[ ! -f "$root/toolchain/env.sh" && "$root" != / ]]; do root="$(dirname "$root")"; done
  if [[ ! -f "$root/toolchain/env.sh" ]]; then echo 'Set LEAN and MATHLIB_LEAN_PATH to the pinned Lean 4.29.0-rc4 / mathlib environment.' >&2; exit 2; fi
  source "$root/toolchain/env.sh"
fi
mkdir -p fresh-build fresh-logs
export LEAN_PATH="$PWD/fresh-build:$MATHLIB_LEAN_PATH"
mods=(SignedQuad SignedRankTwo RankTwoCoefficients CommonDomain SourceDispatcher RootedAudit MeanAndMixed PositiveSource PositiveInverse SourceMixed ProjectionResidual ProjectionODE ProjectionFactored SimplexReduction KernelAffine HarmonicSlot PolarPreserver IteratedSlots EndpointChecks WeightedSlots WeightedStability ZeroSlots ArrayPolynomial ExactWeightedProduct PositiveSlotsBridge PositiveClosure GeneratingKernel IntervalClosure ProjectionInterval BarrierKernel ProjectionBarrier SparseBarrier CommonSourceFinal)
for m in "${mods[@]}";do
  (cd source; "$LEAN" -j1 -o "$OLDPWD/fresh-build/$m.olean" "$m.lean") > "fresh-logs/$m.log" 2>&1
  if grep -Eq 'error:|sorryAx|declaration uses .sorry.' "fresh-logs/$m.log";then echo "Verification failed: $m"; exit 1; fi
done
grep -F 'RankTwo.common_estimate_unconditional' fresh-logs/CommonSourceFinal.log
