#!/bin/sh
set -eu
cd "$(dirname "$0")"
L="${LEAN437_ROOT:-../../research_20261127/verification/lean437}"
L=$(cd "$L" && pwd)
lean="$L/lean-4.37.0-darwin_aarch64/bin/lean"
export LEAN_PATH="$L/check/.lake/build/lib/lean"
version=$("$lean" --version)
echo "$version"
case "$version" in *'version 4.37.0,'*) ;; *) exit 1 ;; esac
printf 'Mathlib source commit '
cat "$L/mathlib.commit"
for src in CapGeometry.lean SliceLift.lean SliceEnergy.lean RepeatAudit.lean SectionPacking.lean; do
    shasum -a 256 "$src"
    if grep -En '(^|[^a-zA-Z])(sorry|admit|axiom|unsafe|implemented_by|native_decide)([^a-zA-Z]|$)' "$src"; then
        exit 1
    fi
    out=$("$lean" "$src" 2>&1) || { printf '%s\n' "$out"; exit 1; }
    printf '%s\n' "$out"
    count=$(grep -c '^#print axioms Vu\.' "$src")
    got=$(printf '%s\n' "$out" | grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]')
    test "$count" = "$got"
    if printf '%s\n' "$out" | grep -Eq 'sorryAx|warning:|error:'; then exit 1; fi
done
echo 'Auxiliary checks passed. No end-to-end CLT theorem is included.'
