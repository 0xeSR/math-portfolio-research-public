#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
( cd original; bash reproduce.sh )
g++ -O3 -fopenmp -std=c++17 verify_n5_integer.cpp -o verify_n5_integer
OMP_NUM_THREADS=4 ./verify_n5_integer
g++ -O3 -fopenmp -std=c++17 verify_n5_integer_emit.cpp -o verify_n5_integer_emit
OMP_NUM_THREADS=4 ./verify_n5_integer_emit > n5_integer_intervals.log
python exact_n5_spectral.py
export LEAN_PATH=.
for mod in HwangExactStratumCounterexample R77N5IntegerSpectral; do
  lean -t0 -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
done
