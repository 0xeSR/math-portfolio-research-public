#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${LEAN:-}" || -z "${MATHLIB_LEAN_PATH:-}" ]]; then
  if [[ -x toolchain/lean-4.29.0-rc4-linux/bin/lean ]]; then source toolchain/env.sh
  else echo "Set LEAN and MATHLIB_LEAN_PATH to the pinned toolchain, or run toolchain/restore-pinned.sh." >&2; exit 2; fi
fi
"$LEAN" --version | grep 95583d74bd14ff8cc2b789347d15dfdad1259f97
python3 verification/clean_replay.py

python3 verification/audit.py
