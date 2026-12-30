# R77 independent HOLD audit (Dec 28, 2026)

## Decision

**Independent computer-assisted proof route, not a first resolution and not a complete Lean proof.** I find the written all-dimensional reduction internally coherent, and independently reproduced its entire finite computational layer including a new integer-only dimension-five verifier. This is a credible alternative proof of the already-claimed theorem using standard classical permanent results; its new estimates and n=5/6 spectral implementation are candidate methodological contributions, not a new theorem of greater scope.

Keep any outward-facing claim scoped to an alternative spectral proof and reproducible exact certificates, with independent expert review and explicit prior credit. Do not clear this as a new conjecture solution or call it fully formally verified. No repo edit, Git action, or external communication was performed.

## Source recovery and replay

The repo copy of the R77 historical folder omitted `source_material/original/verify_n5.cpp`.
A byte-for-byte copy was recovered from the existing authorized master ZIP, historical recovery v39 directory. SHA-256:
`9ca39c0ab024cfc6b525bf755defdaff419e8128bf034fd7fac4dbd07a42f6a3`
matches the historical manifest exactly. Original Python/C++ suite replayed in the isolated audit folder, see `replay.log`:
- n=3: 495 exact rational quartic coefficients; four exact PSD block checks.
- n=4: 3,876 exact rational quartic coefficients; four exact PSD block checks.
- n=5: 56 closed intervals, 1,119,240 directed-double boxes, minimum printed LDL pivot 6.944e-5.
- n=6: 24 exact rational intervals, minimum pivot 3.319e-3.
- n=7–11: exact rational constant-threshold/block and spectral checks.
- n>=12: exact base arithmetic at n=12 and written monotonicity argument.

This audit additionally eliminates reliance on IEEE-754 directed rounding for n=5:
`verify_n5_integer.cpp` is a fixed-grid interval verifier on rational dyadics with denominator 2^40. Addition and subtraction are exact, multiplication and division use exact integer floor/ceiling with signed 128-bit intermediates, square-root ceilings use integer Newton and exact comparison, and every stored endpoint is checked for signed 64-bit representability. Proof-bearing steps use no floating arithmetic; conversion to double exists solely in printing. The search heuristics do not carry any proof burden; final chosen thresholds are checked.

Replay passed all 56 intervals, **1,119,540 integer-directed boxes**, minimum printed pivot **6.943e-5**. The slight box-count difference is expected from a different outward grid. The branch domains are inclusive and every binary split covers its parent. The orthogonal budget and shared rho/sigma deficit are used as outer bounds; endpoint min in the Dittert block branch is valid because of concavity in E. Negative row-product factors use AM–GM upper product bounds before multiplication, so the lower-bound sign is correct. When s(E) may be nonpositive, the code returns trivial zero, avoiding any continuation of the positive-block concavity argument outside its valid domain.

An instrumented variant emits 56 exact dyadic interval rows: `verify_n5_integer_emit.cpp`, `n5_integer_intervals.log`. Independent Python Fraction verifier `exact_n5_spectral.py` checks all 56 marginal/log-series and norm bounds, contiguous interval coverage, 112 cut-order/leakage-cap checks, and constructs exact rational spectral matrices. All 224 leading principal minors are strictly positive. The output JSON gives the positive integer denominator and exact integer matrix for each row.

`R77N5IntegerSpectral.lean` kernel-checks symmetry and every leading principal determinant of those 56 scaled integer matrices using exact integer arithmetic. It contains 56 certificate theorems; each passes strict Lean 4.33.0 with no sorry and independent leanchecker; the axiom reports contain only propext. The linkage from interval inputs to these matrices is replayed in the separate exact Python verifier, not claimed to be Lean-formalized. The standard real-field Sylvester criterion, all low-conductance branch-and-bound reductions, and matrix/permanent theory are not fully formalized.

## Written proof audit

R77's direct n>=5 argument does not invoke Dai's all-dimensional result nor the fixed-exact-zero-pattern attainment assertion. Its true external sources are AM–GM, classical van der Waerden lower bound and equality, Cheon–Wanless Theorem 3.2 (fully indecomposable global maximizer) and Lemma 2.2 (doubly-superstochastic submatrix characterization). KKT differentiability follows directly for the homogeneous polynomial.

- At a global maximizer, row/column sums are positive and P>0 by full indecomposability. Positive-entry multiplier is Phi by Euler's homogeneous identity. Summing per row and column yields the paired equations stated in R77.
- Combining them gives the reversible chain eigenfunction. The eigenvalue-gap upper estimate follows by expansion and RC>=1-d. Nonuniformity follows from the van der Waerden equality case once either marginal is uniform.
- Lemma 3.2: the one-coordinate AM–GM function is monotone away from zero on each side, and the logarithmic integral h is decreasing. The alternating ten-term lower bound for h(b) and positive geometric-tail upper bound for -log(1-d)/d have the stated directions. Centered indicator Cauchy–Schwarz yields the subset bounds.
- Lemma 3.3: the lower stationary side has smaller cardinality under the given half-cut test; leakage E<=2Q by pointwise min(q,1-q)<=2q(1-q); cardinality recovery and quadratic leakage bound follow by summing column masses. The two concave-branch endpoint tests are sound.
- Lemma 3.4: adding the separate row and column Hall deficit inequalities charges only total leakage E, then dividing by two gives E/2. Cauchy–Schwarz on centered signed indicator vectors gives the stated K coefficient. Orthogonal decomposition on each diagonal block gives the n=5 version; the complementary block flips the signed means.
- Lemma 3.5: ordered eigenfunction increments are nonnegative, so its Dirichlet energy dominates the sum of squared jumps times cut flows. The exact covariance matrix has entries pi(L_min)(1-pi(L_max)); entrywise upper bounds suffice because increments are nonnegative. All positive leading minors of diag(w)-lambda*Mbar imply positive definiteness. No sign assumption on arbitrary unrelated eigenvectors is needed.
- All n>=12: gamma recursion, monotone n^3 gamma, monotone block ratio, and monotone (1-c/n)^n are algebraically/AM–GM valid. The n=12 anchors give strict margins on every cut and spectral contradiction uniformly. The displayed decimal orientation values are not proof inputs.
- n=3/4 SOS polynomial identities use correct homogeneous target constants. PSD follows from exact zero row sums, the principal-block LL^T representation and strictly diagonally dominant symmetric residual. These yield uniqueness with the nonnegative quadratic deviation terms. The n=5 inductive block bound uses only n<=4, so it is not circular.

Thus I found no logical gap in the all-order written+computer route after recovering the missing source, subject to the named classical sources. This is an independent internal audit, not a machine-checked full proof or external peer review.

## Prior art and independent contribution

1. X. Dai et al., [A Proof of the Dittert Conjecture via Boundary Rigidity](https://arxiv.org/html/2610.10545v1), Theorems 1.2–1.3, already expressly claims all dimensions. Sections 3 and Appendix A already implement the same Hwang multiplier → reversible chain, cut threshold, block scaling and ordered-path spectral framework in dimensions 7–13; dimension 7 also uses shared-deficit eigenvalue-gap and refined quadratic leakage. R77 must credit these, not claim to invent the framework. R77's E/2 averaged Hall correction, precise stationary covariance matrix and orthogonal n=5 inductive block formulation are technically distinct from the inspected prior section. The n=5/6 spectral extension and direct all-large-n schedule are the defensible method contributions; priority of the exact estimates remains unestablished.
2. Yair Lavi, [A Dittert-like inequality for homogeneous stable polynomials](https://hexagonmath.org/pdf/2611.00197v1), author-hosted Hexagon preprint dated 29 Oct 2026, Theorem 1.1, states a stronger inequality for homogeneous real-stable polynomials. The product-of-linear-forms specialization gives the exact Dittert matrix statement and uniqueness. This is another independent prior all-dimensional proof claim, so any caveat about Dai does not establish priority for R77. The Hexagon identifier is not an arXiv identifier; arXiv 2611.00197 is a different physics paper.
3. J. Li, B. Xiong, Z. Yang, [A Proof of the Dittert Conjecture in Dimension 4 via an Agent-Guided Exact Sum-of-Squares Certificate](https://arxiv.org/abs/2607.29191), gives the stronger n=4 quantitative constant 1/52 rather than R77's 1/128. R77's particular matrices are a separate certificate, not a stronger n=4 theorem.
4. Z. Pang [arXiv:2606.01531](https://arxiv.org/abs/2606.01531) covers n>=17 and B. Kafidov [arXiv:2607.19439](https://arxiv.org/abs/2607.19439) covers n=16 by a shared-deficit scaling argument.
5. Pedro Nascimento's author repository publicly describes an earlier assembled all-dimensional working proof chain, including attributed Lu n=6/7 and other methods; it explicitly distinguishes numerical certificates and written analytical dependencies. Not independently audited here.

## Precise correction: exact-pattern attainment is false as printed

Cheon–Wanless, [Some results towards the Dittert conjecture on permanents](https://users.monash.edu.au/~iwanless/papers/DittertIndecompLAA.pdf#page=9), Lemma 3.4, says a maximizing point exists in any prescribed exact zero-pattern stratum. Earlier in the same paper they define matching zero patterns using iff. The general attainment statement is false. This is a counterexample to that literal statement, **not** a counterexample to Dittert's conjecture.

Let n=3 and consider all strictly positive a,b,c,d,e with total 3, in the support
```
a b c
d 0 0
e 0 0
```
There is no perfect matching, so the permanent vanishes. The exact objective is
`Phi=(a+b+c)de+(a+d+e)bc`.
Set x=b+c, y=d+e, s=x+y=3-a, p=xy. Then
`4 Phi <= a s^2 + (s-2a)p` by the two-variable AM–GM bounds.
For 0<a<=1, use 4p<=s^2 to obtain
`16 Phi <= (3-a)^2(3+a) < 27`;
the strict difference factors as a(9+3a-a^2)>0.
For 1<a<3, the p term is nonpositive, and
`4 Phi <= a s^2 <=4` because
`4-a(3-a)^2=(a-1)^2(4-a)>=0`.
Thus every matrix with this exact pattern has Phi<27/16, but taking
b=c=d=e=(3-a)/4 and letting a decrease to zero approaches 27/16.
The supremum is not attained in the exact five-positive-entry stratum.

`HwangExactStratumCounterexample.lean` proves a stronger order-field formulation algebraically: every such positive matrix admits a strictly better positive matrix in the same exact support, without limits. It passed strict Lean 4.33.0 and independent leanchecker; only standard logical axioms.

Dai Propositions 5.1 and 6.1 use continuity to identify a supremum over the open two-zero stratum and then cite this general attainment claim to obtain a positive seven-parameter maximizer. The literal cited general assertion cannot justify that step. **However**, our explicit pattern above is partly decomposable; it does not refute attainment in Dai's particular fully indecomposable two-zero stratum. Nor does it invalidate an alternative corrected conditional interpretation of Hwang's original averaging lemma. Hwang's complete original 1986 article was not accessible in this audit beyond its publisher abstract ([DOI 10.1016/0024-3795(86)90212-0](https://doi.org/10.1016/0024-3795(86)90212-0)); do not misattribute a false statement directly to Hwang without checking his exact text. Request a specialist audit of the specific attainment implication rather than assert Dai's full theorem false.

## Residual verification limitations

- No full original Mathlib toolchain or end-to-end matrix-valued Lean theorem is available locally; the historic DittertCore scope is unchanged.
- Finite SOS real-polynomial semantics, all-dimension multiplier/Markov/permanent theory, and n=5 low-cut BnB correctness remain written + independently replayed arithmetic, not kernel proofs.
- Source distinction / priority of R77's exact technical estimates is provisional, not a novel theorem claim.
- The exact-pattern counterexample is kernel-checked through its scalar polynomial expression, with the zero-permanent identification from the displayed support elementary and written. No complete fully-indec stratum refutation is claimed.
