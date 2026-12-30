# Literal nonzero-witness counterexamples to Spielman–Teng's cone-transformation conjecture

**Sai Suhas Rangineeni**

## Abstract

We disprove the first printed bound in Spielman and Teng's Smoothed Analysis of Algorithms and Heuristics, Conjecture 13, even for pointed full-dimensional orthants of positive ambient solid angle and independent centered Gaussian noise of any strictly positive scale. A fixed positive-probability Gaussian rectangle yields both a nonzero interior intersection and a nonzero exact boundary intersection, independently of the neighborhood width. We also verify a counterexample to the second literal inequality if the original unrestricted cone quantifier admits zero ambient solid angle. Both proofs use the actual finite-dimensional Gaussian product law, exact matrix action, and true topological boundary. We restore the earlier portfolio proof and add formal nonzero-witness uniform quantifiers and actual ambient angle checks. The corrected positive-solid-angle second question is separate.

## 1. Source

D. A. Spielman and S.-H. Teng, *Smoothed Analysis of Algorithms and Heuristics*, Conjecture 13, author PDF p49: https://www.cs.yale.edu/homes/spielman/PAPERS/focmSmoothed.pdf#page=49.

The first displayed inequality asks for an upper polynomial prefactor in the two dimensions times a positive power of ε/σ for the event that the transformed input cone meets the target cone and also meets an ε-neighborhood of its boundary. The printed event includes the apex; the following proof does not depend on that convention. The second displayed inequality instead requires that all intersections lie in a boundary neighborhood whose width is ε times the angle of the target cone.

## 2. First assertion — false even with solid pointed cones and nonzero witnesses

**Theorem 1.** Fix any square dimension d≥2 and noise scale σ>0. Let both cones be K=C=R^d_+, and let A be a d×d matrix with independent N(0,σ²) entries. There is a strictly positive probability p_d, independent of ε≥0 and σ>0, that AK meets both int C and ∂C at nonzero points. Consequently the advertised ε/σ tail cannot hold for any positive exponent, even with arbitrary fixed finite dimension-dependent prefactor. No constants with lower dimension thresholds or an upper positive-noise threshold repair the first assertion.

**Proof.** Consider the closed entrywise box with all entries in [σ,2σ] except the entry at row 1 column 2, which lies in [−2σ,−σ]. Independence and positive one-dimensional Gaussian densities give p_d>0. The matrix is a σ-Gaussian perturbation of the zero center, which meets the source Frobenius norm normalization. Scale invariance of the centered Gaussian box probability makes p_d independent of σ>0.

Let a and b be the first and second columns of any matrix in the box. Then a has all coordinates positive, b has strictly negative first coordinate and all other coordinates positive. Take x=e₁ and y=e₁+t e₂ with t=a₁/(−b₁)>0. Both x,y∈K. Their images satisfy Ax=a∈int C and Ax≠0, and Ay=a+t b has first coordinate zero and all other coordinates strictly positive. Thus Ay∈∂C and Ay≠0 (since d≥2). The boundary witness has distance exactly zero to ∂C, so it lies in every nonnegative-width boundary neighborhood. Consequently the probability of the first event even with both witnesses required nonzero is at least p_d.

The cones are closed convex pointed and have nonempty interior, with positive ambient standard-Gaussian solid angle. Fix any proposed finite constants and choose square d sufficiently large and any positive σ below the proposed σ₀. The right-hand side tends to zero as ε↓0 for every positive exponent. This contradicts p_d>0. ∎

## 3. Second assertion — literal arbitrary-cone quantifier

**Theorem 2.** Let K=R^d_+, C={z∈R^d_+: z₁=0}, and A as in Theorem 1. The second printed inequality is false if ambient solid angle zero is admitted, even with a nonzero intersection.

**Proof.** C is a closed convex cone contained in a proper hyperplane, so its true ambient topological boundary equals C and its ambient spherical/Gaussian solid angle is zero. The same box and y witness as above give Ay∈C, Ay≠0. Every point of AK∩C lies in ∂C, hence lies in the exact boundary neighborhood at width ε·0=0. Thus the probability is at least p_d for every ε>0, while any proposed positive-power upper bound tends to zero. ∎

Theorem 2 does not disprove a corrected second assertion requiring a positive ambient angle or changing to relative/angular frontier. Theorem 1 already disproves the printed combined conjecture with both cones strictly solid. We do not claim this restored package closes the repaired second conjecture. The literal lower-dimensional face's normalized ambient Gaussian angle is explicitly verified zero in Lean, not treated as an arbitrary parameter.

## 4. Formal proof and reproducibility

The recovered original modules SpielmanConeBoundary, SpielmanConeProbability, SpielmanConeFinal, and SpielmanConeSecond establish actual orthants, full-dimensionality, pointedness, true boundary, exact matrix-column witness, actual Gaussian product box mass and no uniform tail. The new module SpielmanC13LiteralRestored adds endpoints:
- SmoothedGaussian.ConeBoundary.no_uniform_nonzero_tail;
- SmoothedGaussian.ConeBoundary.orthant_gaussian_angle_pos;
- SmoothedGaussian.ConeBoundary.face_gaussian_angle_zero;
- SmoothedGaussian.ConeBoundary.no_second_at_actual_angle.

All new printed endpoints directly compiled with standard axioms only [propext, Classical.choice, Quot.sound]. The complete dependency closure and replay script are included, with pinned Lean 4.29.0-rc4 and mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1. This archive restores an already reported historical exact candidate and strengthens its explicit source endpoints, not an additional independent career-question count.

## 5. Novelty and related literature

The source event's apex issue is elementary, and we do not claim publication-level novelty for it. The geometric nonzero interior/boundary box counterexample shows failure even after simply excluding the apex and taking full-dimensional pointed cones. Targeted source and literature review previously found no matched printed first-conjunct full-dimensional nonzero counterexample; the precise independent priority status remains for final scholarly audit. Standard smoothed conic condition results bound a true near-infeasibility or tangency event, not the printed event asserting simultaneous interior and boundary intersection. They are not contradicted. The corrected positive-angle angular second statement was investigated elsewhere in the portfolio; those source files are not claimed restored here.

**AI disclosure.** AI assisted mathematical exploration, formalization, manuscript drafting and literature screening. The specified Lean kernel endpoints verify the actual counterexample arithmetic, geometry, topology, probability and real-power limiting inequality. Independent scholarly review of novelty and source interpretation remains appropriate.
