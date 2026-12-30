#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 assemble_v6.py
if command -v tectonic >/dev/null 2>&1; then
  tectonic -X compile --only-cached --keep-logs Monitored_Circuit_Phases_v6.tex
else
  pdflatex -interaction=nonstopmode -halt-on-error Monitored_Circuit_Phases_v6.tex
  pdflatex -interaction=nonstopmode -halt-on-error Monitored_Circuit_Phases_v6.tex
  pdflatex -interaction=nonstopmode -halt-on-error Monitored_Circuit_Phases_v6.tex
fi
