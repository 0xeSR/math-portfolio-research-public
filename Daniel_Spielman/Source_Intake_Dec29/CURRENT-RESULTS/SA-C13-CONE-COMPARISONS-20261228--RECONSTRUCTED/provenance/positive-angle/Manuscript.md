# A positive-solid-angle Gaussian frontier estimate for unit cone inputs

**Sai Suhas Rangineeni**

## Abstract

We give an independently reconstructed proof of a repaired part of Spielman–Teng Conjecture 13. Let K be a closed subset of R^m, C a closed convex cone in R^n with positive ambient standard Gaussian solid angle Θ, and A an arbitrary deterministic center perturbed by independent centered Gaussian entries of variance v=σ²>0. Consider the images Ax of unit x∈K. The probability that at least one such image belongs to C but every such image in C lies within εΘ of its ambient frontier is at most

    128 m(m+1)(n+1) ε / sqrt(2πv),  ε>0.

No hypothesis on the deterministic center is needed. This is a normalized unit-input version of the second printed inequality, not the unnormalized literal first/second statement or the angular-normalized image-direction bound. The main innovation of this reconstruction is a directional Gaussian slab argument avoiding radial-coordinate integration.

## 1. Actual Gaussian angular band

**Lemma 1.** Let G be a standard Gaussian vector in R^n and y be unit. For 0≤r≤1/2,
P(0≤⟨G,y⟩≤r||G||)≤4r(n+1).

**Proof.** Gaussian orthogonal decomposition writes G=B+ty, where t is standard scalar Gaussian independent of the residual B. If 0≤t≤r||G||, triangle inequality gives t≤r(||B||+t), hence t≤2r||B||. Conditional on B, this interval has probability at most its length since the scalar Gaussian density is bounded by 1. The residual norm has expectation ≤2E||G||≤2(n+1), since ||G||≤1+||G||² and the exact Gaussian squared norm moment is n. Integrate. ∎

## 2. Solid angle supplies a unit interior direction

**Lemma 2.** For C a closed convex cone of positive ambient standard Gaussian measure Θ, n≥1, there is a unit u satisfying ⟨u,y⟩≥δ||y|| for every y in the inner dual cone C*, where δ=Θ/[16(n+1)].

**Proof.** Set w=E[1_C(G) normalize(G)], with normalize(0)=0 and normalize(x)=x/||x|| otherwise. Then ||w||≤Θ. For a unit dual y, ⟨G,y⟩≥0 on C. Apply Lemma 1 with r=Θ/[8(n+1)]≤1/2. At least Θ/2 of the total Gaussian probability lies in C and outside the band, and on that event ⟨normalize(G),y⟩≥r. On the rest of C it is nonnegative. Thus ⟨w,y⟩≥Θ²/[16(n+1)]. If the dual contains a nonzero point then w≠0 and u=w/||w|| satisfies the bound, first for unit y then by scaling. If the dual contains only zero, any unit u works. ∎

## 3. Actual signed-line shallow image geometry

For closed K and a convex cone C, consider the event of any unit-input feasible image but no unit-input image with closed dual margin at least R: a deep image has ⟨Ax,y⟩≥R||y|| for every y∈C*. Fix a unit u from Lemma 2. Each unit x has a signed coordinate at least 1/(m+1). Label by this coordinate i and sign b. Along the unit Frobenius direction w_i,b=sign(b) u e_i^T, as matrix line parameter increases by t, the image of x increases by t sign(b) x_i u. The original hit witness satisfies all nonnegative dual inequalities; after a parameter increase exceeding R(m+1)/δ it would be deep. Consequently within each label the shallow event has line-section diameter at most R(m+1)/δ. Closedness of the hit and deep events follows by compact projection of the unit-input witness. The exact Gaussian line-section bound, applied to 2m possible labels, yields

    P(unit hit and no deep image) ≤ 4m R(m+1)/(δ sqrt(2πv)).

## 4. Frontier endpoint

**Theorem.** Under the Abstract assumptions the claimed bound holds.

**Proof.** A deep image Ax with margin R has its open R-ball inside C by dual separation and Cauchy–Schwarz. Every frontier point is thus at distance ≥R. Take R=2εΘ and δ from Lemma 2. A hit with all feasible unit images within εΘ of the frontier cannot be deep for this R. Substitute into the signed-line bound and cancel Θ. ∎

## 5. Source and verification

Source: D. A. Spielman and S.-H. Teng, Smoothed Analysis of Algorithms and Heuristics, Conjecture 13, author PDF p49, https://www.cs.yale.edu/homes/spielman/PAPERS/focmSmoothed.pdf#page=49. The separate literal counterexample was already reconstructed. This result requires positive ambient Gaussian angle and normalizes input witnesses to unit length; it does not claim the image-direction/angular-normalized endpoint or zero-angle repair. Standard Gaussian bounds and cone duality are classical; exact source-specific quantitative repair is the historical scope, rebuilt here using an alternative slab/mean proof. No duplicate historical count.

Lean 4.29.0-rc4 + mathlib 294b7c26a7cac74c34b43ddace82c85ebff331b1. Four new directly verified modules print only standard mathematical axioms. Endpoints: C13Repair.unit_depth_gaussian, angular_band, mean_lower_unit, unit_margin_of_angle, unit_frontier_gaussian. The packet includes the complete ten-module ordered local source closure and replay script. Fresh all-closure replay not yet performed, beyond direct checks against the pinned previously verified dependency oleans.

**AI disclosure.** AI assisted proof reconstruction, formalization, source checking and manuscript drafting. The named Lean theorem endpoints have been kernel checked; novelty and broader source interpretations remain subject to independent scholarly review.
