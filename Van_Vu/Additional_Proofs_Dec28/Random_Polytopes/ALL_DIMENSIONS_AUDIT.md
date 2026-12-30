# Audit of the all-dimensional volume CLT manuscript

25 December 2026. Internal mathematical review by Codex, which also worked on the manuscript. No independent referee review is implied.

[Manuscript](random_polytopes_all_dimensions.pdf) · [Source](random_polytopes_all_dimensions.tex) · [Lean coverage](lean/SLICING_VERIFICATION.md) · [Log](lean/verify_slicing.log)

The reviewed TeX file has SHA-256 `a934301f6fc543d862a6619d5a4aef31a96dc1a58e5c151d541f99540ce34616`.

## Assessment

I found no missing mathematical implication in the paper argument on this pass. The conclusion is for each fixed integer d ≥ 2, uniformly over full-dimensional convex bodies after volume normalization. The constants and rates depend on d. The proof gives no convergence guarantee for dimension increasing with sample size. The result concerns volume. The full theorem has no machine verification.

## Checks against possible failure modes

### 1. Net construction and the point bound, lines 142–229

The enlarged members must retain disjoint original parts, even when the induction uses a nonmaximal subfamily. Their half Macbeath regions have volume comparable to s and a half-space containing their centers retains at least half. Maximality is needed to cover inputs, never to bound multiplicity. For intersecting half regions, supporting heights at the two centers differ by at most a factor three. The translation of centers costs at most two symmetric radii. Thus the required enlargement is at most 3d+3, within 5d+6. Moving the center of the input by minus half a support vector leaves a half-sized symmetric translate inside the cap. The finite grid loses a factor two in radius and still supplies a common test body for every assigned input.

In the dual argument use only caps containing the tested origin. Positive symmetric volume puts the origin in the interior, so P is bounded. Level 3 has height 2aᵢ+4hᵢ ≤ 6hᵢ. The dual patches have volume at least c/s since the symmetric hull is contained in the difference body. At a shared slope, radial rescaling to level two forces the other cap inside the enlarged first cap. Disjoint original parts then bound the number of patches sharing a slope. The cap of P defined using the ellipsoid center has volume O(1/s) since applying its inequality to both ends of each ellipsoid diameter bounds the absolute dual pairing by 4. The elementary wet estimate on P gives

    N/s ≤ C |P|^(1−1/d) s^(−1/d).

Multiplying by s gives exactly the exponent 1−1/d. No smoothness or positive curvature enters.

### 2. Symmetric lift, lines 233–263

The horizontal body B can protrude outside the cap section S. This causes no problem since S and B both lie inside the doubled section. After normalizing B, the cone volume bounds the norm of every point of S by C a/b. Thus the horizontal correction −r(u+v)/2 belongs to B when r = c b/a. The corrected tips sum to zero and are at heights ±hr/(1+r), even when the original chord is tilted. The volume of the resulting two cones is at least c h b²/a. Only containment in K is needed for this bound. The points on the boundary where b vanishes contribute no section measure.

### 3. Weighted induction, lines 265–353

For a fixed width group and a height class let a = r s/W and h ≍ δW. Lifting at a test center gives ambient symmetric volume at least c δ r s. One assigned original cap suffices to prove this lower bound at the shared center. The point bound counts all assignments there. There are only boundedly many test centers per covering index. This gives maximum load B₀ ≤ C (δr)^(−1+1/d).

At an arbitrary covered point, writing b for the symmetric slice volume, the lift instead yields

    s/w ≤ C (δr)^−1 (a/b)².

Raising to e = 2·4^(−d) produces exactly the weight of the preceding dimension since 2e = 4^(−(d−1)).

**Alternative check of the repetition cost.** Let Gᵢⱼ be the integral on the slice of the product of the two enlarged net indicators with the lower-dimensional weight. Every entry is nonnegative. The inductive hypothesis gives a principal sum at most C a |T| on every subset T. Write lᵢ for the load, B₀ for its maximum, and Tₖ for indices with lᵢ > k. Then

    Σᵢⱼ lᵢ lⱼ Gᵢⱼ ≤ B₀ Σᵢⱼ min(lᵢ,lⱼ) Gᵢⱼ
                      = B₀ Σₖ Σᵢ,ⱼ∈Tₖ Gᵢⱼ
                      ≤ B₀ C a Σᵢ lᵢ.

This independently confirms a single maximum-load factor. The finite matrix statement passed Lean 4.37 in [RepeatAudit.lean](lean/RepeatAudit.lean). Its principal-sum premise comes from induction in the paper.

The integral of the class size over heights costs at most C m δW. Multiplication by the section scale a recovers m s δr. Hence the net exponent after losses is 1/d − 2·4^(−d) > 0. Minkowski sums the square roots over two geometric series. No measurable choice of nets is required since the left-hand integrand counts the original labeled sections and the right-hand bound depends only on measurable class sizes.

At a point with vertical symmetric width L, every active width lies between L/2 and C(s/w)L. The lower bound follows by contraction from a supporting point and the upper by normalizing the symmetric core and using the cone bound. The number of occupied dyadic groups is therefore logarithmic and absorbed by the reserved weight. The interval base case integrates an inverse quarter power at each end.

### 4. Poisson estimates, lines 355–525

The moment used in the largest Gram row is uniform in the row, with integral at most C s m^(1/p) by Hölder. The scale count follows by squaring mⱼ t/2 ≤ (tV C mⱼ sⱼ)^(1/2), giving mⱼ ≤ C 2ʲ V. This is applied after the multiplicity theorem and creates no circular dependence.

Differentiating the common and two private Poisson components gives precisely the product of add-one differences because each first-order term cancels. Conditioning on the common process gives the variance lower bound by Jensen. In the Stein calculation the derivative of thinning contributes a factor u, bounded by one. The product difference has two mixed terms and one squared second-difference term. B ≤ A controls the latter. The remainder has both cubic and quadratic upper bounds, whose minimum is bounded by the pth power for 2 < p ≤ 3.

For the second hull difference, monotonicity leaves two nonzero cases. If both sites individually exclude an empty separating cap, every such cap contains both. In the opposite case the convex path of separating affine functionals must encounter a parameter nonnegative on both sites. The empty initial configuration is covered by the whole body. Tiny caps are enlarged only at level zero where the indicator is certain. Large empty caps have an empty subcap of the highest tested volume.

### 5. Variance and fixed sample size, lines 527–594

In normalized coordinates the top of the scaled simplex is at most (3/4)(−7/32)+(1/4)(1/32) = −5/32, strictly below −1/8. All old points are above −1/8 on the stated event. The event probability is bounded below uniformly in the cap and n for fixed d. Monotonicity prevents cancellation of the add-one effect. The test balls U are disjoint across original caps, so the variance lower bound sums without any independence requirement between these events.

In the increment cross term, after conditioning on the two new points the first r points are still independent uniforms. The later empty-test indicators are dominated by the earlier ones, including when r′ = r+1. Thus conditional Cauchy–Schwarz gives the mixed bound without assuming independent increments. Centering contracts the L² distance. The variance comparison justifies standardizing the fixed-size variable for large n. The relative coupling cost n^(−1/4)+n^(−1/(2d)) is absorbed by V^(−c_d).

The sole external asymptotic lower bound for divergence of V is [Bárány, Theorem 4.1](https://www.renyi.hu/~barany/cikkek/105.pdf#page=6), with the volume-one normalization and dimension-dependent constants. The theorem uses John's ellipsoid normalization as a standard geometric input.

## Limits of the verification

The current run prints 18 axiom reports. Two belong to earlier routes, leaving 16 applicable to this paper. These are selected lemmas, not 16 independent validations of the full proof. In particular the geometric volume inputs, the weighted integral induction over Lebesgue measure, and the stochastic estimates have not been connected into a Lean proof of Theorem 1. This audit makes no priority claim.
