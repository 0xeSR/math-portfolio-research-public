# Hybrid minimum-distance bounds for linear turbo-like codes

**TC001 · Daniel Spielman · Yale University**

[Manuscript](TC001.pdf) · [TeX source](TC001.tex) · [Lean source and verification](Lean_Source_and_Verification.zip) · [Independent source and scope audit](SOURCE_SCOPE_AUDIT.md)

Complete written and fresh full principal source proof of Bazzi–Mahdian–Spielman §IV first bullet: interpolating repeat-convolve and parallel systematic finite linear memory architectures. Hybrid bound on actual codeword distance for each interleaver; k=3,M=2u,n=2^(24u),u≥16 gives bound ≤2^(15u), factor ≥2^u smaller than both published upper expressions. Thirteen pinned Lean modules with actual stream, codeword and Hamming distance, independent leanchecker PASS. No arbitrary nonlinear encoder claim or universal strict improvement. Distinct from TC002.

Same historical source identity, counted once. Zenodo: [10.5281/zenodo.25792571](https://doi.org/10.5281/zenodo.25792571).
