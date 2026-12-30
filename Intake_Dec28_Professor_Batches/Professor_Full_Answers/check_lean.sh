#!/bin/bash
# Checks every Lean file of this folder, three at a time (a few minutes). Usage: check_lean.sh LEAN
# LEAN is a command that runs Lean 4.37.0 with Mathlib v4.37.0 on one file. Without it, run "lake build" in each lean/ folder instead.
cd "$(dirname "$0")"; [ -n "$1" ] || { sed -n 2,3p "$0"; exit 2; }
lean="$1"; tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; k=0
for f in */lean/*.lean; do b="$tmp/$(echo "$f" | tr / _)"; ( "$lean" "$f" > "$b.out" 2>&1 </dev/null; echo $? > "$b.code" ) & k=$((k+1)); [ $((k % 3)) = 0 ] && wait; done; wait
bad=0
for f in */lean/*.lean; do b="$tmp/$(echo "$f" | tr / _)"; n=$(grep -cE "depends on axioms|does not depend on any axioms" "$b.out")
  if [ "$(cat "$b.code")" != 0 ] || [ "$n" -eq 0 ] || grep -qE "sorryAx|error" "$b.out" || grep "depends on axioms" "$b.out" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | tr -d ' ' | grep -qvE '^(propext|Classical\.choice|Quot\.sound)$' ; then echo "FAILED $f"; bad=1; else echo "ok  $f  ($n theorems listed)"; fi; done
[ $bad = 0 ] && echo "all files ok"; exit $bad
