#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "Running Theorem 1 & Theorem 2 verification suite..."
python3 verify_theorems.py
echo "Verification complete. Results saved to verification_results.json."
