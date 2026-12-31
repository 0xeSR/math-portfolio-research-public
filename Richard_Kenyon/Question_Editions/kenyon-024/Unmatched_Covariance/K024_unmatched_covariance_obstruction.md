# K024: an unmatched two-site covariance forbids every deterministic site assignment preserving the cited mark

**Exact theorem.** Let μ be the unweighted zero-field infinite-volume matching law of the 12–6–4 flag lattice, and ν the wired directed square-tree parent law with weights (left,up,right,down)=(25,25,14,1). In each primitive dimer cell use translated black flag 5, as in the existing exact line correspondence. Write X_c for the indicator that its matched edge is a 6/4 edge. Write Y_p for the indicator that square-tree vertex p has its parent immediately above it. Then there does not exist even a deterministic assignment f:Z²→Z² of these flag cells to tree sites, with a coupling of the two laws satisfying X_c=Y_{f(c)} almost surely for every c. The assignment need not be translation-equivariant, injective, linear, periodic, continuous, local, geometric, or preserve distances. In fact it cannot preserve just the two selected cells c=(0,0) and c′=(1,0) at *any* pair of target sites. The same argument applies to any other fixed choice of one black-flag orbit after a lattice symmetry.

This gives a rigorous negative answer to the sitewise geometric version of the source's proposed coincidence-explaining weighted correspondence, considerably stronger than the former horizontal mismatch or two-native-lines obstruction: here even unknown, arbitrary non-equivariant deterministic site locations cannot realize these two marks. The original source, Kenyon–Propp–Wilson, *Trees and Matchings*, arXiv:math/9903025v2 §7, suggests a weighted bijection analogous to their square-octagon construction, without explicitly insisting on preserving these mark variables at predetermined sites. Their §4 classwise urban renewal is an exact local replacement rather than sitewise singleton mark preservation. Thus this theorem does **not** exclude configuration-dependent location assignments, more elaborate mark mixtures, or the nonlocal line-preserving probability-space correspondence already supplied. The existing periodic local-move Newton polygon obstruction deals with a different natural class (§4 analogue). Not a claim of unrestricted impossibility or full source resolution.

## 1. Exact covariance formulas from the source-derived kernels

Use the notation and symbols in K024/main.tex §§2–3 (dimer and tree symbols). The unweighted six-black, six-white cell Kasteleyn determinant of the 12–6–4 flags, at unit weights, is

    P(z,w)=11−w−w^−1−z−z w^−1−z^−1−z^−1 w.

The mark numerator for a 6/4 edge at black flag 5 is 5−w. This follows directly from its corresponding adjugate entry (the full column determinant computation is in the existing Column24 and line24.py). For any translations of the same flag the dimer mixed-cylinder determinant therefore uses the Fourier coefficient K_D(x,y)=[z^x w^y](5−w)/P, not only on a vertical line. The standard periodic bipartite dimer formula applies to the zero-field law; the determinant is bounded away from zero on the unit torus, P≥5, so the absolutely convergent coefficient series and no-choice inverse are valid.

For the directed tree, the outgoing weighted Laplacian and row-restriction determinant yield the same type of kernel. After the diagonal gauge and division by five, the denominator may be written

    Q(z,w)=13−w−w^−1−5z−(14/5)z^−1.

The up mark numerator is again 5−w. The usual symmetric horizontal gauge used in the line formula has coefficients sqrt(14) for both horizontal directions; replacing them by 5 and 14/5 is another diagonal gauge. Indeed every path coefficient is multiplied by a fixed positive factor determined solely by its horizontal displacement, since opposite steps are multiplied by reciprocal constants. The factor at the reversed displacement cancels in the covariance. A possible reversal of the horizontal Fourier convention is immaterial to the set of square-tree covariances; opposite displacements give the same covariance by translation invariance. The vertical convention may also be reversed simultaneously; it replaces candidate displacement by its reflection. Diagonal row replacement affects only the chosen sites, so the two-site determinant applies to any pair of distinct square vertices, not only a vertical line. Absolute convergence follows either from the symmetric gauge or from the current diagonal-dominant sum 2+5+14/5<13 and the finite wired-box inverse limits already justified in the manuscript.

For J=D,T let G_J(x,y)=[z^x w^y](1/P or 1/Q), respectively, and K_J(x,y)=5G_J(x,y)−G_J(x,y−1). For any nonzero displacement, subtracting the product of the common one-point marginals from the two-by-two determinant gives

    C_J(x,y)=−K_J(x,y) K_J(−x,−y).

This is independent of the row/column orientation convention and preserves all gauge cancellations. The previous exact shared one-line law confirms equality of the one-point marginals, but not off-line covariances. We will show

    −2544/10^6 < C_D(1,0) < −2542/10^6,                  (I)

and every nonzero square-tree displacement has covariance outside the CLOSED interval [−2544/10^6,−2542/10^6]. In particular exact equality is impossible, even in cases where the tree displacement is not the corresponding nearest lattice neighbor.

## 2. Exact finite walk coefficient bounds, with error controlled by a geometric series

Multiplying the tree denominator by five is useful:

    1/Q = 5/(65−5w−5w^−1−25z−14z^−1).

For either model write the inverse as

    γ/(b−Σ_j a_j z^(s_j) w^(t_j)),

where b and γ are positive integers, each a_j is a positive integer, and B=Σ a_j<b. D has (γ,b,B)=(1,11,6), and T has (5,65,49). Its Fourier coefficients are absolutely convergent nonnegative path sums. Let c_k(x,y) be the total integer-weighted count of length-k steps with prescribed total (x,y). Initialize c_0(0,0)=1, other positions zero, and iterate by adding each step with its given integer weight. Then at length cutoff M,

    G_lower(x,y)=Σ_{k=0}^M γ c_k(x,y)/b^(k+1)
    G_upper(x,y)=G_lower(x,y)+γ/(b−B) · (B/b)^(M+1).

The upper bound simply sums all omitted walks, not an appeal to numerical integration. The companion verify_K024_unmatched_covariance.py uses M=65, exact integer counts, a common denominator b^(M+1), and rational interval arithmetic. For each kernel difference subtract the appropriate upper/lower endpoints. For covariance multiply the two enclosures by taking minimum/maximum of the four endpoint products with the minus sign. Thus every resulting interval is mathematically certified.

The finite output establishes:

- D(1,0) covariance lies in [−25431312/10^10,−25431311/10^10], strictly within (I).
- all 420 nonzero tree displacements satisfying |x|+|y|<15 lie outside the closed interval (I): 4 strictly below and 416 strictly above it. The closest tested displacement is (−2,0) (or its reverse), whose enclosure is [−25832079/10^10,−25832060/10^10]. The exact finite safety margin from (I) exceeds 3/100000.

The decimal-looking printed intervals are actually outward-rounded fractions to the displayed common denominator; checks use the full rational values. There is no floating-point or heuristic cutoff.

For all remaining tree displacements, set d=|x|+|y|≥15. Each of G_T(x,y), G_T(x,y−1), G_T(−x,−y), and G_T(−x,−y−1) requires at least d−1 cardinal-lattice steps, because each step has Manhattan length one. Bounding by all walks of at least that length gives each coefficient ≤(5/16)(49/65)^(d−1). Consequently

    |C_T(x,y)| ≤ 36(5/16)^2 (49/65)^(2d−2)
              ≤ 36(5/16)^2 (49/65)^28 < 2/1000.

The strict final inequality is checked with exact rational powers, and 0.002<0.002542. Hence every nonzero displacement in the entire infinite square lattice is excluded, not only those searched. The zero displacement has the nonnegative variance of Y and is excluded because (I) is strictly negative.

## 3. Logical obstruction and why the source remains partially open

Suppose one coupling and deterministic function f preserved the two 6/4 marks at the chosen dimer cells as the two up-parent marks at f(c),f(c′). Then their covariance would equal that of the corresponding two tree sites. If mapped to the same tree site, the latter is a nonnegative variance, impossible. Otherwise stationarity of the tree law makes the covariance one of the excluded C_T displacements. This contradicts (I). Therefore there is no such assignment for even a single neighboring pair of these flag cells, a fortiori no global sitewise mark-preserving geometric correspondence. No independent definition of what a valid geometric map must do to the lattice axes is needed.

The exact source asks for a weighted correspondence accounting for one-point coincidences analogous to the square-octagon construction; it never expressly requires every selected dimer 6/4 indicator to be deterministically identified with an up-parent indicator at a fixed tree site. Therefore this rules out the entire deterministic-site-mark interpretation but does not prove impossibility of every weighted correspondence under the original open-ended wording. The existing measure-space Borel coding along a single vertical line remains consistent, since the forbidden D pair is horizontal. Configuration-dependent mappings and more general local weighting without exact mark matching are not addressed. Do not label the unrestricted source answer complete or claim a principal Lean proof; this is a rigorous finite-certificate negative result within the stated natural class.
