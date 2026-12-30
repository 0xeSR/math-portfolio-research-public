#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TEXMF='{/usr/share/texlive/texmf-dist,/etc/texmf,/var/lib/texmf}'
mkdir -p texformat
if [ ! -s texformat/pdflatex.fmt ]; then
  (cd texformat && pdftex -ini -etex -interaction=nonstopmode -halt-on-error -jobname=pdflatex -progname=pdflatex pdflatex.ini > makefmt.txt 2>&1)
fi
export TEXFORMATS="$(pwd)/texformat:"
if [ ! -s pdftex.map ]; then
  cat /usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/cm.map \
      /usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/cmextra.map \
      /usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/latxfont.map \
      /usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/symbols.map \
      /usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/euler.map > pdftex.map
fi
python3 rebuild_source.py
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error Monitored_Circuit_Phases_v12_Reconstructed.tex > "build_pass$pass.txt" 2>&1
done
