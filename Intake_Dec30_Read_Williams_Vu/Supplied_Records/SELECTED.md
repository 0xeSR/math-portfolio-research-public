# Selected manuscripts

Sai Suhas Rangineeni · Research collection

These unrefereed papers are recommended starting points for mathematical review. The links lead to the exact question, the paper and its formal verification project. The distinction between the formal theorem and the analytic or geometric argument matters in evaluating these claims.

## V010 · A sharp atom threshold for inhomogeneous symmetric random matrices

Van Vu · [Section 10, Conjecture 10.2 on p. 23. The manuscript treats both diagonal conventions.](https://arxiv.org/pdf/0711.2696v1#page=23)

A single deterministic set contains the supports of every sparse image of the shift. The key checks are independence of the reserved rows and the order of conditioning when excluding isolated vertices. The final section derives the worst-case singularity probability in the critical window.

**Proposed answer** — Yes for any fixed or independent diagonal. The proposed result gives the exact worst-case limiting singularity probability in the critical window and permits any deterministic graph of random positions of minimum degree above half by a fixed fraction. An unrestricted dependent diagonal makes the literal statement false.

**Formal scope** — Lean proves the common support bound for sparse linear images, the singleton obstruction, the spanning column selection, the nullity-drop and Schur steps, and the exposure, overlap and drift inequalities. The probability argument, simultaneous estimates and limit are given in the manuscript.

[Manuscript](papers/V010/V010.pdf) · [LaTeX source](papers/V010/V010-TeX.zip) · [Lean project](papers/V010/Vu010.zip)

## H010 · Sign variation does not characterize the amplituhedron

Lauren Williams · [Problem 3.17, following Lemma 3.16 on p. 14. The separate extension problem 3.14 has an earlier counterexample.](https://arxiv.org/pdf/1608.08288v2#page=14)

A three-row integer matrix passes every sign-variation test but four positively dependent cross products rule out any admissible two-plane. The last two lemmas raise the parameters independently. At the smallest ambient dimension after the square case, the positive ambient plane can be prescribed.

**Proposed answer** — No. At (n,k,m)=(8,2,5) a three-row integer certificate supplies every separator but rules out a totally nonnegative two-plane. The construction extends to all k ≥ 2, m ≥ 5, n ≥ k+m+1. At n=k+m+1 it works for every positive W.

**Formal scope** — Lean checks the strict sign separators and variation exclusions, the pivot recovery of every annihilating row, the cross-product dependency, the nonexistence of a nonnegative rank-two pair, and the scalar estimates for extensions. The Grassmannian interpretation and dimension extensions are in the paper. The exact rational supplement tests larger cases.

[Manuscript](papers/H010/H010.pdf) · [LaTeX source](papers/H010/H010-TeX.zip) · [Lean project](papers/H010/Harvard010.zip)

## H009 · A positively oriented flag matroid with no realization over any field

Lauren Williams · [Question 1.6 on p. 5. The single-exchange equations are specified in Definition 3.2 and orientation in Definitions 4.1–4.2.](https://arxiv.org/pdf/2208.09131v5#page=5)

A pair of ranks three and seven on ten elements passes every sign condition. Four short Plücker equations align the first three terms of the two mixed equations, leaving one product that would have to vanish. The same polynomial separates a full-support finite point of the positive flag Dressian from the tropical flag variety.

**Proposed answer** — No. Two positroids of ranks 3 and 7 on ten elements satisfy every signed incidence test, yet no nested pair of linear spaces over any field has these supports. There is also a full-support finite weight vector satisfying all positive tropical single-exchange relations outside the ordinary tropical flag variety.

**Formal scope** — Lean checks both minor tables, all 2,025 mixed sign tests, the field-independent Plücker obstruction and nonexistence of an orthogonal pair. It also verifies the finite tropical mixed minima and their support. The paper explains complementary minors, the positive lifts and the tropical conclusion. An independent exact program checks the rank-seven dual and all three kinds of relations.

[Manuscript](papers/H009/H009.pdf) · [LaTeX source](papers/H009/H009-TeX.zip) · [Lean project](papers/H009/Harvard009.zip)

## Y009 · Transition values and flexibility in one-dimensional Gaussian spin glasses

Nicholas Read · [Section IV.B on p. 13, prediction of zero exponents for the transition value and flexibility below one. Definitions (28)–(29) and discussion (38)–(46).](https://arxiv.org/pdf/1709.05270v3#page=13)

Both local width exponents vanish, including at the endpoint. The critical estimate uses a different Gaussian decomposition for each witness block. The signed winding argument treats the stiffness exponent at one and leaves an upper bound open between one and two.

**Proposed answer** — Both exponents are zero for 1/2 < σ ≤ 1. The proposed proof gives uniform interval bounds, covariance r^(−2σ+o(1)) and transfer to the limiting excitation laws. It gives the stiffness exponent at σ = 1 and bounds elsewhere. The stiffness law on the open interval 1 < σ < 2 remains a separate question.

**Formal scope** — Lean verifies the mixed-block witness and overlap, the odd-triangle obstruction, the one-dimensional Gaussian integration identity on affine pieces, slope-jump estimates, the passage from interval mass to a variance bound and the scale calculations. The probability bounds and their application to the model are assembled in the manuscript.

[Manuscript](papers/Y009/Y009.pdf) · [LaTeX source](papers/Y009/Y009-TeX.zip) · [Lean project](papers/Y009/Yale009.zip)

## Y008 · Uniqueness of the ground-state pair in a one-dimensional Gaussian spin glass

Nicholas Read · [Section IV.B, p. 11, extending the conclusion of Proposition 5 on ground states. Rungs are defined in (20) and (21) on p. 6.](https://arxiv.org/pdf/1709.05270v3#page=11)

Read predicts both regulated limits for the whole summable range. This paper also addresses nonstationary ground states. Check the two distinct conditioning steps in the auxiliary Gaussian estimate, the narrow-strip factor for long bonds and uniformity when short bonds at one cut are fixed.

**Proposed answer** — The proposed proof gives a single pair of infinite-volume ground states related by global spin reversal for every exponent above one. Both regulated sums converge at all cuts, simultaneously for all ground states. The argument permits nonstationary variances comparable to the power law and gives a quantitative dyadic tail bound.

**Formal scope** — Lean checks the block metric and covering transfer, optimization and scale estimates, the strip iteration, almost-sure convergence from summable expectations, the weak-cut probability bound and the deterministic rigidity argument. The stochastic comparison, independence constructions, model-specific bounds and connection of the modules are proved in the manuscript. This is a partial formalization.

[Manuscript](papers/Y008/Y008.pdf) · [LaTeX source](papers/Y008/Y008-TeX.zip) · [Lean project](papers/Y008/Yale008.zip)

## Y007 · Counting clustered quantum Hall wavefunctions on a torus

Nicholas Read · [Final paragraph before the acknowledgments on p. 7, together with the periodic exclusion rule on pp. 6–7](https://arxiv.org/pdf/cond-mat/0601678v2#page=7)

The 2006 torus problem asks for a derivation from wavefunctions. Read the smooth-curve upper bound and the odd-flux determinant together. The strongest check independent of the cyclic recursion is the exact restriction rank on three elliptic curves.

**Proposed answer** — The proposed derivation identifies the dimension on every smooth complex elliptic curve with the number of indexed cyclic occupations obeying the adjacent-pair bound. It includes the odd-flux saturated case, a center-of-mass factor for extra pair zeros, the fermionic count and a correction for overcounting when using endpoint upper bounds.

**Formal scope** — Lean checks polarized determinant vanishing at a triple coincidence, the cyclic palette decomposition and gap rules, the endpoint correction, and the numerical identities in the cover and dimension arguments. The algebraic geometry, degeneration and assembly are in the manuscript. Independent exact checks include kernels on three smooth cubics.

[Manuscript](papers/Y007/Y007.pdf) · [LaTeX source](papers/Y007/Y007-TeX.zip) · [Lean project](papers/Y007/Yale007.zip)

## H008 · Vanishing positroid intersection without a deficient plabic subgraph

Lauren Williams · [Conjecture 6.6 on p. 29, with the orientation and deletion conditions of Proposition 6.5 on pp. 28–29](https://arxiv.org/pdf/2508.02891v2#page=29)

Three lines meet away from the twelve boundary columns. This gives the rank-three family that forces vanishing. The contraction table and a separate differential calculation exclude the proposed subgraph in every move-equivalent graph.

**Proposed answer** — No. At k = m = 4 on twelve boundary points the intersection number is zero and the rank-three containment condition holds. Every coordinate contraction has dimension at least the required threshold, so no permitted subgraph can be a witness. Direct sums extend the counterexample to all k ≥ 4 at m = 4.

**Formal scope** — Lean verifies the complete minor, support, bounded affine permutation and contraction computation on the two matrices, and the row projection and parameter recovery identities over a field. A second program independently computes the ranks of the projected chart differentials. The Grassmannian incidence and the implication from subgraph deletion are established in the manuscript.

[Manuscript](papers/H008/H008.pdf) · [LaTeX source](papers/H008/H008-TeX.zip) · [Lean project](papers/H008/Harvard008.zip)

## V009 · Singularity of matrices with independently permuted rows

Van Vu · [Section 3.3, immediately after Theorem 3.9 on p. 13. Both the exponential and sparse multiplicity refinements are treated in one paper.](https://arxiv.org/pdf/2512.21779v2#page=13)

The hard step is to make one comparison row work for all prospective normal vectors of large support. The critical window also requires excluding every other type of dependence when there is no all-modal column.

**Proposed answer** — Writing d for the number of entries outside a most frequent value, the proposed bound is exp(−c d) for d ≥ C log n. In particular it covers a linear gap and every fixed positive power gap. At d = log n + s with s converging to a constant the singularity probability tends to 1 − exp(−exp(−s)). No perturbed or superexponential estimate is claimed.

**Formal scope** — Lean checks the real-line sublevel-set volume growth for sine phases, the basis extension and summation used in the exchange, the coordinate bound, and several sparse-column and probability inequalities. The finite characteristic-function comparison, conditioning, combinatorial probability estimates and limiting arguments are completed in the manuscript. Supplementary enumeration uses exact arithmetic.

[Manuscript](papers/V009/V009.pdf) · [LaTeX source](papers/V009/V009-TeX.zip) · [Lean project](papers/V009/Vu009.zip)

## V007 · Real roots and critical points of randomly permuted polynomials

Van Vu · [Section 12.1, last bullet on p. 52, the explicit case wᵢ = i and its fixed derivatives. See the polynomial convention on p. 12.](https://arxiv.org/pdf/2512.21779v2#page=52)

The prediction for the first n positive integers is (log n)/π real zeros to first order. The moment argument is essential for using the Gaussian limit inside an expectation. The paper also treats derivatives and changing empirical means.

**Proposed answer** — For derivative order d the leading term is (1+√(2d+1)) log n / (2π). The undifferentiated polynomial has leading term (log n)/π. The normalized count converges in every finite positive moment. A more general theorem allows bounded standardized lists, repeated values, zeros and changing mean. It does not classify all unbounded arrays.

**Formal scope** — Four Lean modules prove a finite projection spacing estimate, a disk-factor loss and rare-count moment inequality, the real trigonometric limits yielding the constants, and mean-square convergence from the stated separated-scale correlation bounds. The analytic and probabilistic proofs supplying those bounds, including the functional Gaussian convergence, are in the manuscript. Exact Sturm checks supplement the proof.

[Manuscript](papers/V007/V007.pdf) · [LaTeX source](papers/V007/V007-TeX.zip) · [Lean project](papers/V007/Vu007.zip)

## V003 · The sharp maximum atom of a permutation dot product

Van Vu · [Section 12.1, second bullet, page 52, referring to Corollary 3.3 on page 11, version 2](https://arxiv.org/pdf/2512.21779v2#page=52)

The leading constant for the maximum atom is the point to audit. The last section gives a second route to the reduction to dense integer lists. The local limit and conditioning arguments then do the work needed for the sharp result.

**Proposed answer** — Yes. The maximum point probability is at most (12/√(2π) + o(1)) n^(-5/2), attained asymptotically by the two consecutive lists. This also answers the sharper Hunter–Pohoata–Zhu conjecture. Both conclusions count as one Vu item.

**Formal scope** — Lean verifies the dense product packing theorem and progression growth for arbitrary finite real sets, and converts the progression-size bound supplied by the cited inverse theorem into the log-free estimate. It checks the rescaling and variance arithmetic. The external inverse theorem, analytic local limit, limiting constant and stability proof are in the paper.

[Manuscript](papers/V003/V003.pdf) · [LaTeX source](papers/V003/V003-TeX.zip) · [Lean project](papers/V003/Vu003.zip)

## V008 · An almost sure linear approximation for random hypergraph counts

Van Vu · [Theorem 1.8 and the explicit uniformity-three problem on p. 4, with the summability issue in (32) on p. 22](https://arxiv.org/pdf/1607.08865v3#page=4)

A fourth-moment bound handles the uniformity-three case left open in the original comparison. The same argument works for prescribed sequences of simple patterns whose maximum degree grows sufficiently slowly.

**Proposed answer** — Yes, with both limsup and liminf in the common infinite hypergraph coupling. The count after standardization differs almost surely by o(1) from the standardized edge count. The proof applies to any fixed sequence of nonempty simple k-uniform patterns at fixed k ≥ 3 with maximum degree o(log n / log log n).

**Formal scope** — Lean verifies the tensorized fourth-moment estimate on binary product spaces, the overlap double sum, the exponent gains from component and degree bounds, and the almost sure transfer of both oscillation limits under summable tails. The pattern enumeration, its asymptotic estimates, the classical edge law and the application to random hypergraphs are given in the paper.

[Manuscript](papers/V008/V008.pdf) · [LaTeX source](papers/V008/V008-TeX.zip) · [Lean project](papers/V008/Vu008.zip)

## H004 · Counting positroid tiles by bitonic permutations

Lauren Williams · [Section 5, Question 5.16, p. 25, version 2](https://arxiv.org/pdf/2404.03026v2#page=25)

The formula can be used on a positroid given by a basis oracle, without constructing any tiling. Its mathematical input is the published Parke–Taylor identity. The new step isolates one simplex from every tile.

**Proposed answer** — Yes. Count k-subsets of {2,…,n−1} whose bitonic cyclic word passes n basis tests. The accepted words give exactly one simplex per tile in every tiling, with no choice of a subdivision required.

**Formal scope** — Lean proves the minimum-exponent criterion, sign calculation and passage from the normalized finite sum identity to the cardinality of the zero-defect words. The original tile identity is an input. The descent correspondence and basis test are given in the manuscript. The included program checks the classification through n = 9.

[Manuscript](papers/H004/H004.pdf) · [LaTeX source](papers/H004/H004-TeX.zip) · [Lean project](papers/H004/Harvard004.zip)

## Y006 · The ground multiplet of the antiperiodic Grassmannian rotor

Nicholas Read · [Appendix D, p. 100, prediction after (88) about the lowest-energy states at odd angle and the splitting of the multiplicity](https://arxiv.org/pdf/2606.07041v1#page=100)

The paper computes the kinetic operator and separates the candidate ground type from all other highest weights. The conclusion concerns the collective rotor. The formal comparison includes all even dimensions.

**Proposed answer** — Yes. For the kinetic operator induced by the sigma-model action, the only lowest type is the middle exterior power. Its m+1 copies have energies m² + m/4 − j(m−j) in Casimir units, for 0 ≤ j ≤ m. The bottom occurs once for even m and twice for odd m. This concerns the collective rotor.

**Formal scope** — Lean verifies the all-rank strict energy comparison from weight dominance in two coordinate orders, including the minimum of the shifted weight functional and both parity cases of the extremum. The kinetic metric, group theory supplying the weights, and branching multiplicities are established in the paper.

[Manuscript](papers/Y006/Y006.pdf) · [LaTeX source](papers/Y006/Y006-TeX.zip) · [Lean project](papers/Y006/Yale006.zip)

## V006 · Small windows for joint permutation sums along general score curves

Van Vu · [Theorem 2.10 follow-up on p. 9 and the nonpolynomial extension question in Section 12.1 on p. 52, counted jointly](https://arxiv.org/pdf/2512.21779v2#page=52)

The circle estimate gives a common reason for the nonconsecutive-degree and nonpolynomial extensions. The last section proves the localized form relevant to sampling near one end of a polynomial.

**Proposed answer** — Yes. Positive-density spacing in each projection suffices in any fixed dimension. It holds for the stated polynomial families of arbitrary distinct positive degrees and for fixed analytic score curves with no affine relation. Both fine scales retain Gaussian decay at the exact radius with bounded scores. The two fine-scale statements need no bound on the largest weight difference.

**Formal scope** — Lean checks the projection estimate for all finite lists with the specified spacing, including the integer and fiber counts, the quadratic loss, saturation on weight pairs, the square mass identity and the finite two-block product estimate. The Fourier and probability arguments and the curve applications are in the paper.

[Manuscript](papers/V006/V006.pdf) · [LaTeX source](papers/V006/V006-TeX.zip) · [Lean project](papers/V006/Vu006.zip)

## AI disclosure

OpenAI Codex assisted with the research, arguments, formalization, checks and writing.
