# A two-site obstruction to origin labels in the open exclusion process

**Written answer status: Complete negative answer to the physical birth-certificate-preserving interpretation; permissive relabeling is separately scoped.**

Sai Suhas Rangineeni

[Read the paper](H005.pdf) · [LaTeX source](H005-TeX.zip) · [Revised Lean project](Principal_Lean_Edition/H005-Lean-Source-and-Verification.zip) · [Historic Lean project](Harvard005.zip)

**Revised GitHub principal formal edition (prior Zenodo DOI; update pending):** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791157) · [PDF](Principal_Lean_Edition/H005.pdf) · [LaTeX](Principal_Lean_Edition/H005.tex) · [Lean sources and replay](Principal_Lean_Edition/H005-Lean-Source-and-Verification.zip). Eight standard-axiom declarations, fresh trust-zero Lean 4.34.1 and independent kernel replay PASS. Exact equal-rate two-site kernel obstruction under stated stationary, projected-hop and origin-preservation conditions; excludes broader model interpretation and ancillary refinements.

## Question

Can particles and holes retain their entry boundary as a label under a projection to the ASEP and have stationary masses given by the corresponding tableau borders?

Sylvie Corteel and Lauren Williams, [Tableaux combinatorics for the asymmetric exclusion process and Askey–Wilson polynomials](https://arxiv.org/pdf/0910.1858v3#page=24), Section 8.3, pp. 24–25, and Definition 2.1, pp. 4–5, version 3.

## Answer

No. On two sites the mandatory interior exchange sends more mass into the reverse labelled pair than its entire target mass. This uses the entry-history meaning in Section 8.3, so an interior hop cannot relabel particles or replace them through the reservoirs.

## Permissive relabeling comparison (new)

An exact 16-state stationary kernel permitting relabeling meets the two-site common-rate projection and boundary entry conditions. Its five integer finite certificate endpoints passed fresh Lean 4.37.0 trust-zero compilation and separate kernel checker replay; interpolation to all common rates is written. This demonstrates the need for the physical origin-preservation hypothesis, not an arbitrary-size/rate existence result.

## Scope of verification

Lean enumerates the off-diagonal choices at two sites and proves that no nonnegative kernel can meet the stationary, projected-hop and origin-preservation conditions for all equal rates above 3/5. It separately checks the strict interior example and the unequal-rate balance contradiction. The identification of physical bulk moves with label preservation is explained in the paper.

The main declaration is \`OriginFlux.impossible\`. This distribution includes 8 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The original question interprets the labels as the actual entry history of each particle or hole. Results about lifts to unlabelled tableaux or systems without reverse boundary rates do not impose this history. Searches for the problem number, exact terminology, four labels and stationary counterexamples found no earlier answer.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
