#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p cache mathlib4
if ! [ -x lean-4.29.0-rc4-linux/bin/lean ]; then
  curl -fL --retry 2 --max-time 300 https://github.com/leanprover/lean4/releases/download/v4.29.0-rc4/lean-4.29.0-rc4-linux.tar.zst -o lean.tar.zst
  tar --zstd -xf lean.tar.zst
fi
lean-4.29.0-rc4-linux/bin/lean --version | grep '95583d74bd14ff8cc2b789347d15dfdad1259f97'
if ! [ -e mathlib4/.git ]; then
  (cd mathlib4; git init -q; git remote add origin https://github.com/leanprover-community/mathlib4.git; git fetch --depth=1 origin 294b7c26a7cac74c34b43ddace82c85ebff331b1; git checkout -q FETCH_HEAD)
fi
[ "$(git -C mathlib4 rev-parse HEAD)" = 294b7c26a7cac74c34b43ddace82c85ebff331b1 ]
source env.sh
(cd mathlib4; lake exe cache get)
