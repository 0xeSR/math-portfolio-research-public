# Weighted low-stretch spanning trees in O(m log n) time

**SG015 · Daniel Spielman · Yale University**

[Manuscript](SG015.pdf) · [TeX source](SG015.tex) · [Lean source and verification](Lean_Source_and_Verification.zip) · [Independent source and scope audit](SOURCE_SCOPE_AUDIT.md)

Complete written answer to the weighted running-time question of Elkin–Emek–Spielman–Teng, §6: deterministic O(m log n) comparison/arithmetic time for arbitrary positive physical edge lengths, preserving the original stretch guarantee with average stretch O(log n (log log n)^4). This uses a size-gated Kruskal coarsening and reduction to the published KMP solver; it is not the separate optimal O(log n) stretch question. Two fresh strict Lean modules establish supporting combinatorial and lifting arithmetic statements; full graph realization, KMP theorem and asymptotic time proof are written/cited, not end-to-end formalized. Independent written proof audit passed; priority provisional.

Distinct source ID SG015, separate from the 41 supplied current packages and from SG009 and SG018. No Zenodo DOI; strict publication hold.
