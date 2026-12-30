#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=${1:?Usage: bash replay.sh PATH_TO_R198_BASE_SOURCE}
base=$(realpath "$base")
(cd "$base" && sha256sum -c "$here/BASE_SHA256SUMS.txt")
work=$(mktemp -d "${TMPDIR:-/tmp}/r198_operational_root.XXXXXX")
trap 'find "$work" -type f -name "*.olean" -delete; rm -f "$work"/*.lean' EXIT
while read -r hash p; do cp "$base/$p" "$work/$(basename "$p")"; done < "$here/BASE_SHA256SUMS.txt"
for p in "$here"/*.lean; do cp "$p" "$work/"; done
cd "$work"; export LEAN_PATH="$work"
lean --version
while read -r hash p; do m=$(basename "$p" .lean); lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean"; leanchecker "$m"; echo "PASS BASE $m"; done < "$here/BASE_SHA256SUMS.txt"
for m in R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198CacheProgram R198RecoveryPrimitives R198CandidateProgram R198ChoiceProgram R198RecoverProgram R198OutputProgram R198RepairProgram R198GraphProgram; do lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean"; leanchecker "$m"; echo "PASS FRESH $m"; done
