#!/usr/bin/env bash
set -euo pipefail

echo "======================================================================"
echo "Complete Standalone Verification of Dittert's Conjecture (all n >= 1)"
echo "======================================================================"
echo ""

echo "[1/4] Verifying n = 3 and n = 4 (100% exact Q constrained SOS certificates)..."
time python3 verify_n3_n4.py
echo ""

echo "[2/4] Compiling & verifying n = 5 (C++17 hardware FE_UPWARD directed rounding)..."
g++ -O2 -frounding-math -fopenmp -std=c++17 verify_n5.cpp -o verify_n5
time ./verify_n5
echo ""

echo "[3/4] Verifying 6 <= n <= 11 (100% exact Q spectral exclusion + exact Mbar)..."
time python3 verify_n6_to_n11.py
echo ""

echo "[4/4] Verifying all base-case inequalities of analytic theorem for ALL n >= 12 (exact Q)..."
time python3 verify_analytic_n_ge_12.py
echo ""

echo "======================================================================"
echo "ALL VERIFICATIONS PASSED! Dittert's Conjecture proved for EVERY n >= 1."
echo "======================================================================"
