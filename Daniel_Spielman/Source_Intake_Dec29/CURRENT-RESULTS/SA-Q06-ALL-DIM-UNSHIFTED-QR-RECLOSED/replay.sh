#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ -n "${QR_LEAN_ENV:-}" ]; then
  source "$QR_LEAN_ENV"
elif [ -f ../../toolchain/env.sh ]; then
  source ../../toolchain/env.sh
fi
: "${LEAN:=lean}"
: "${MATHLIB_LEAN_PATH:=${LEAN_PATH:-}}"
: "${MATHLIB_LEAN_PATH:?Supply QR_LEAN_ENV, or run in pinned mathlib lake env with LEAN_PATH}"
"$LEAN" --version | grep -F '4.29.0-rc4'
out="$(mktemp -d "${TMPDIR:-/tmp}/qr-source-check.XXXXXXXX")"
mkdir -p "$out"/{objects,logs}
export LEAN_PATH="$out/objects:$MATHLIB_LEAN_PATH"
cd source
while IFS= read -r mod; do
  printf 'Checking %s\n' "$mod"
  "$LEAN" -j1 -o "$out/objects/$mod.olean" "$mod.lean" > "$out/logs/$mod.log" 2>&1 || { cat "$out/logs/$mod.log"; exit 1; }
done < ../modules.txt
cat "$out/logs/QRClosedGaussian.log"
if grep -E 'sorryAx|declaration uses .sorry.|^.*: error:' "$out"/logs/*.log; then exit 1; fi
printf 'Checked from sources in %s\n' "$out"
