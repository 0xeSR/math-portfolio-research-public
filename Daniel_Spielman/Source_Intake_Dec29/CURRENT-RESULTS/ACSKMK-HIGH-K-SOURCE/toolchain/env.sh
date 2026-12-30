# Source this in bash
TOOLCHAIN="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export LEAN="$TOOLCHAIN/lean-4.29.0-rc4-linux/bin/lean"
export PATH="$TOOLCHAIN/lean-4.29.0-rc4-linux/bin:$PATH"
ML="$TOOLCHAIN/mathlib4"
export MATHLIB_LEAN_PATH="$ML/.lake/build/lib/lean"
for PK in "$ML"/.lake/packages/*; do
  MATHLIB_LEAN_PATH="$MATHLIB_LEAN_PATH:$PK/.lake/build/lib/lean"
done
export MATHLIB_LEAN_PATH
export LEAN_PATH="$MATHLIB_LEAN_PATH"
export XDG_CACHE_HOME="$TOOLCHAIN/cache"
