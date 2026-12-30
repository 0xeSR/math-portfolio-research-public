#!/bin/sh
# Checks which need only Python 3 (no extra packages). Stops at the first failure.
set -e
cd "$(dirname "$0")/code"
python3 verify.py
for n in 3 4 5; do python3 monomial_factor.py $n; done
for n in 3 4 5; do python3 check_lean_definitions.py $n; done
python3 check_lean_definitions_11_3.py
for n in 3 4 5; do python3 multiline_general_u.py $n; done
rm -rf __pycache__
echo "ALL CHECKS PASSED"
