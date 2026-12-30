#!/bin/bash
# Checks every file of this folder with Lean 4.37.0 and Mathlib v4.37.0, three files at a time (about one minute).
# Usage: check_all.sh [command that runs lean on one file]
# Without an argument it uses the Lean setup of the original project if that is present, and otherwise
# "lake env lean" in this folder. In the second case run "lake exe cache get" once before.
cd "$(dirname "$0")"
project="../../../independent_review_claude_20261127/lean/full437/lean.sh"
if [ -n "$1" ]; then run=("$1"); elif [ -x "$project" ]; then run=("$project"); else run=(lake env lean); fi
command -v "${run[0]}" >/dev/null || { echo "Lean not found (${run[0]}). See README.md"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
one() { "${run[@]}" "$1" > "$tmp/$1.out" 2>&1; echo $? > "$tmp/$1.code"; }
k=0
for f in *.lean; do one "$f" & k=$((k+1)); [ $((k % 3)) = 0 ] && wait; done
wait
: > check.log; bad=0
for f in *.lean; do
  out="$(cat "$tmp/$f.out")"; code=$(cat "$tmp/$f.code")
  n=$(printf '%s\n' "$out" | grep -c "depends on axioms\|does not depend on any axioms")
  if [ "$code" != 0 ] || [ "$n" -eq 0 ] || printf '%s' "$out" | grep -q "sorryAx\|error" || grep -nE "^[^-]*\b(sorry|native_decide|axiom)\b" "$f" | grep -vq "print axioms"; then s=FAILED; bad=1; else s=ok; fi
  echo "$s  $f  ($n theorems listed)" | tee -a check.log
  printf '%s\n' "$out" | grep "axioms\|error" >> check.log
done
[ $bad = 0 ] && echo "all files ok" | tee -a check.log
exit $bad
