# FFC-S-TRANSFORM-EXTENSION — A common signed domain for finite multiplicative convolution

The question following Marcus–Spielman–Srivastava Theorem 1.13 asks whether reciprocal S-transform submultiplicativity can hold for a larger collection than nonnegative-rooted polynomials. For every degree d≥2, the answer is affirmative: all nonnegative-rooted monic polynomials together with x^(d−2)(x²−dmx+[d(d−1)/2]b), m>0 and −m²/2≤b<0, form a strictly enlarged convolution-closed class with the same inequality for all pairs and all w>0. Both operands may have negative roots. The actual rightmost logarithmic-derivative inverse is used with the ordinary zero-polynomial convention. Prior one-sided extensions are credited; no unrestricted mixed-sign theorem or global priority is claimed.

- Primary source: https://link.springer.com/article/10.1007/s00440-021-01105-w (discussion after Theorem 1.13).
- Manuscript: `FFC-S-TRANSFORM-EXTENSION.pdf` / `.tex`.
- Formal proof: `Lean_Source_and_Verification.zip`.
- Principal endpoint: `RankTwo.common_domain_theorem`.
- All 33 modules passed strict source replay, independent final kernel closure accepted, only standard axioms.

This is one source ID, not another count of the classical positive-positive theorem or its one-sided extensions.

**Zenodo preprint:** [10.5281/zenodo.25792786](https://doi.org/10.5281/zenodo.25792786).
