#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
if [[ -n "${PINNED_TOOLCHAIN:-}" ]]; then
  source "$PINNED_TOOLCHAIN/env.sh"
else
  bash toolchain/restore-pinned.sh
  source toolchain/env.sh
fi
"$LEAN" --version | grep 95583d74bd14ff8cc2b789347d15dfdad1259f97
test "$(git -C "$ML" rev-parse HEAD)" = 294b7c26a7cac74c34b43ddace82c85ebff331b1
B="$(mktemp -d)"; trap 'rm -rf -- "$B"' EXIT
export LEAN_PATH="$B:$MATHLIB_LEAN_PATH"
while read -r mod; do
  echo "Checking $mod"
  (cd "$ROOT/source" && "$LEAN" -j1 -o "$B/$mod.olean" "$mod.lean")
done < verification/module-order.txt
