#!/bin/bash
set -euo pipefail
: "${Q8_DEP:?set Q8_DEP to directory containing original GilbertQ7Graph, GilbertQ7Fit, GilbertQ8 .olean files}"
export LEAN_PATH="$PWD:$Q8_DEP"
(cd "$Q8_DEP"; sha256sum -c "$OLDPWD/DEPENDENCIES.sha256")
lean -t 0 -DwarningAsError=true -o GilbertQ8Sharp.olean GilbertQ8Sharp.lean >GilbertQ8Sharp.strict.log 2>&1
leanchecker GilbertQ8Sharp >GilbertQ8Sharp.kernel.log 2>&1
! grep -qE 'sorryAx|error:' GilbertQ8Sharp.strict.log
