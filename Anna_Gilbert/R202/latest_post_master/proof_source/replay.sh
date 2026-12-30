#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd);base=$(realpath "${1:?Usage: bash replay.sh BASE}")
(cd "$base" && sha256sum -c "$here/BASE_SHA256SUMS.txt")
work=$(mktemp -d "${TMPDIR:-/tmp}/r202_unrooted_root.XXXXXX");trap 'find "$work" -type f -name "*.olean" -delete; rm -f "$work"/*.lean' EXIT
while read -r hash p; do cp "$base/$p" "$work/$(basename "$p")"; done < "$here/BASE_SHA256SUMS.txt"
cp "$here"/*.lean "$work/"; cd "$work";export LEAN_PATH="$work";lean --version
while read -r hash p;do m=$(basename "$p" .lean); lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean";leanchecker "$m";echo "PASS BASE $m";done < "$here/BASE_SHA256SUMS.txt"
for m in R202UnrootedTree R202GraphTransfer;do lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean";leanchecker "$m";echo "PASS FRESH $m";done
