# R72 monitored-circuit manuscript recovery audit

## Source identity and scope

- Original authorized archive: Monitored_Circuit_Phases_v6_Source.zip
- Original archive SHA256 (verified by parent recovery): a413ee21589aef5998ae103a4cf502bc003f8a63f94c66537be15a50bca40e68.
- Preserved extracted original: v6_original/ (including original PDF, source, scripts and original logs).
- Reconstructed standalone manuscript: Monitored_Circuit_Phases_v12_Reconstructed.tex and matching PDF.
- Reconstructed V12 is **not** a byte-identical recovery of the lost V12 source or PDF. It consists of the recovered V6 standalone source, 17 exact durable LaTeX supplement notes and three reconstructed proof sections from surviving audited notes. The later validated theorem statements and scope were reconstructed; no previous build/verification log is claimed to have survived.
- The three reconstructed proofs are R72_v10_recovered_upper_separator.tex (upper spectral tail and persistent separators), R72_v12_temporal_record_curvature.tex (record curvature and finite-memory sampler), and R72_v12_bell_composition.tex (two-sided Bell composition and stationary overlap). The other 17 supplement files are restored exact durable note contents. Two long display equations were line-wrapped in the final assembly without mathematical changes; the source recipe records these differences.
- Author line and PDF author metadata: Sai Suhas Rangineeni. Generic AI disclosure appears at the end. Independent external review and historical priority pending. The phase-wide positive-density implication of exponential passive lifetime is explicitly unresolved. No fully formalized/Lean-certification claim.

## Fresh reconstruction checks

- reconstruction_recipe.json records exact V6 source and supplement hashes, ordering, applied patches, inserted section headers and final disclosure.
- rebuild_source.py replayed successfully against the recovered files and regenerated the reconstructed standalone TeX byte-for-byte (not the lost prior V12).
- Reconstructed TeX SHA256: 50e6c7d50a8ad99a41289e0d3d175d0dba145d90b18e871bed72ccdd2b1d9f5a.
- Reconstructed PDF SHA256: e5e0cff4ce273ad8add730f27a14934388a8776e053f13719dfe12f08d52916b.
- Final PDF: 167 A4 pages, 1,295,867 bytes.
- Fresh pdflatex passes completed. Final pass has no unresolved references/citations, multiply defined labels, missing characters, font warnings, or overfull boxes. All font entries embedded; the inherited figure uses embedded Type 3 DejaVu fonts (visible rendering checked).
- Every page was rendered and inspected in 11 labeled contact sheets. Automated page geometry check found no text outside page bounds, unexpected low-text page, or unresolved question-mark references. Detailed high-resolution inspection of title, inherited figure, repaired long equations, latest low-boundary theorem and disclosure showed no clipping or overlap.
- QA contact sheets and individual page thumbnails are intermediate images, not required in the final compact backup. Keep qa/page_geometry.json and this audit if compact storage is needed.

## Fresh finite checks (not analytic proof or Lean certification)

- Original V6 run_checks.sh re-executed (5 Python and 4 Node exact finite checks); exit 0. Fresh output: fresh_checks/v6_replay.txt. Original logs remain separately under v6_original/checks/.
- The exact V8 qubit parity/profile/threshold BigInt certificate was extracted from the recovered LaTeX verbatim block into fresh_checks/v8_qubit_v4_certificate.js and replayed; exit 0, PASS. Fresh output: fresh_checks/v8_qubit_v4_replay.txt.
- These are finite algebraic/combinatorial checks, not formal verification of the manuscript's analytic quantum information theorems. No new Lean verification is claimed for this family.

## Compact backup guidance

Include this audit, final standalone PDF/TeX, the recipe and rebuild script, assembly order, source supplements, inherited figure, fresh logs/certificate, final build log and qa/page_geometry.json. Preserve the authorized recovered V6 archive separately or by its exact SHA256 (already in Library). Exclude 27 MB QA thumbnails, local regenerated texformat, temporary build artifacts and duplicate rebuild verification TeX from user-facing backup unless needed for a specific review.

The local TeX Live format/cache had been lost in the executor rollback. build_recovered.sh documents the self-contained local format and font-map recovery from the installed TeX source/font tree; no system package modification was necessary.
