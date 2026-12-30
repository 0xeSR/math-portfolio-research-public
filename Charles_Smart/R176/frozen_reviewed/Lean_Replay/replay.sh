#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
while IFS= read -r mod; do
  lean -t 0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
done < ORDER.txt
