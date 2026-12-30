#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
for module in GilbertQ7Graph GilbertQ7Fit GilbertQ7Clone; do lean -t 0 -DwarningAsError=true -o "$module.olean" "$module.lean"; leanchecker "$module"; done
