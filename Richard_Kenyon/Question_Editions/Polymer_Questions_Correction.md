# Scope correction: Kenyon–Winkler polymer questions K063 and K064

**30 December 2026.** The earlier catalog classified these manuscripts as complete resolutions. That classification was too strong. Both are now listed as **partial resolutions**. Original Zenodo v1 files and historical verification receipts are preserved. Revised manuscript PDFs, LaTeX sources and Lean packages with corrected scope metadata are now available in this repository. The original Lean theorem sources and receipts are byte-identical; no fresh replay or Lean proof of the new written results is claimed. The corrected v2 editions are now published on Zenodo within their original DOI families. Both the revised and historic version links are provided below.

Source: Richard Kenyon and Peter Winkler, [*Branched Polymers*, arXiv v1, §4 items 2–3](https://arxiv.org/pdf/0709.2325v1#page=16); also the [published 2009 version, §8 questions 2–3](https://math.dartmouth.edu/~pw/papers/polymer.pdf#page=15). The latter explicitly asks whether equal-radius individual volumes are rational multiples of the full angular-volume factor.

## K063

[Revised manuscript](kenyon-063/kenyon-063.pdf) · [Corrected v2 DOI](https://doi.org/10.5281/zenodo.25810591) · [Original v1 DOI (superseded)](https://doi.org/10.5281/zenodo.25732186) · [Lean supporting statements](kenyon-063/Kenyon063.zip)

The manuscript gives a convergent mesh lower sum and an explicit written shell-error estimate of order \(M^{-1/2}\) for fixed tree and positive radii. The revised paper includes an exact normalized-volume calculation for nonadjacent rotation strata of one eight-vertex tree and a collision-integral reduction for the adjacent strata. It does not supply a general evaluated individual-tree volume formula or settle the equal-radius rationality question in the published version. The Lean evidence checks the mesh construction, displacement, convergence and conditional angular-window inequalities. It does not resolve the complete original question.

## K064

[Revised v3 manuscript (GitHub; Zenodo update pending)](kenyon-064/kenyon-064.pdf) · [Corrected v2 DOI](https://doi.org/10.5281/zenodo.25810646) · [Original v1 DOI (superseded)](https://doi.org/10.5281/zenodo.25732192) · [Lean supporting statements](kenyon-064/Kenyon064.zip)

The finite angular quadrature gives enclosures of expected graph and Euclidean diameters for fixed size. The v2 paper omitted the proposed sublinear Euclidean bound and tail estimate pending review. The GitHub v3 edition restores the independently reviewed written sublinear Euclidean moment upper bound (without the stronger uniform tail claim), retains the packing and prescribed-path bounds, and adds exact cut-area and cut-perimeter pair-moment identities, a weighted edge-split identity and Brunn–Minkowski lower bounds; the expected random-pair graph distance is at least (2/3+o(1)) times sqrt(n). These do not settle the requested asymptotic orders. It does not determine the asymptotic order or exponent of either expected diameter. The Lean evidence checks finite weighted-sum, maximum-stability and scalar inequalities, not the claimed asymptotic theorem.

**Neither manuscript is claimed to settle the respective open question.** The finite approximation methods are retained for their actual scope. This reclassification follows scrutiny of the original questions; it does not claim independent validation of the other manuscripts in the collection. Feedback identifying an overstated claim is appreciated.
