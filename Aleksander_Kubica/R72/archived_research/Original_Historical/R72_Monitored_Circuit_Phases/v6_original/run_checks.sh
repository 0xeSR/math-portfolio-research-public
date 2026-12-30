#!/bin/sh
set -eu
cd "$(dirname "$0")"
for f in verify_constants_v2.py verify_v4.py verify_v5.py verify_local.py verify_v6.py; do
 python3 "$f"
done
for f in verify_clifford_masks.js verify_haar_mask.js verify_full_matching_clifford.js verify_full_matching_haar.js; do
 node "$f"
done
