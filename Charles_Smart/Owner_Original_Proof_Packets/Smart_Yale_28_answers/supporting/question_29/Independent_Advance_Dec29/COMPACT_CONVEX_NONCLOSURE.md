# Compact convex C¹ obstruction to dense-threshold tightness

December 29, 2026. Partial methodological result for Sheffield–Smart, *Vector-valued optimal Lipschitz extensions*, arXiv:1006.1741, Question 5.1. It is NOT a counterexample to tight extensions in the full class of unconstrained Euclidean Lipschitz extensions. In particular unrestricted scalar extensions on an interval have the affine tight extension.

## Proposition

There is a compact convex family K of scalar C¹ functions on [0,1] all having the same boundary data, compact even in the C¹ norm, with no tight member relative to K. For every bounded USC cap ψ on (0,1), the set {u∈K : L_u≤ψ} is compact. Consequently the existence of simultaneous b-minimal maps for every finite set of threshold levels (under the closed-cap argument) does not force a single map b-minimal at every dense set of levels, even under uniform convergence of both functions and local slopes.

## Construction

Choose the continuous nonnegative bump φ(x)=8 max(1−4x,0) on [0,1], with support [0,1/4], integral 1, and maximum 8. For each integer n≥4 let a_n=1−2^(−n), and choose the continuous piecewise-linear cutoff χ_n with χ_n=0 on [0,1−1/n], χ_n=1 on [1−1/(2n),1], and linear between. Put

c_n = ∫₀¹ a_n(1−x)χ_n(x) dx,
h_n(x)=x−a_n(1−x)χ_n(x)+c_n φ(x),  h_∞(x)=x,
u_n(x)=∫₀ˣ h_n(t) dt, u_∞(x)=x²/2.

All u_n and u_∞ have boundary values 0 and 1/2. Since 0<c_n≤1/(2n²), on the bump support h_n≤1/4+4/n²≤1/2. On the upper cutoff support x≥3/4, h_n≥x−(1−x)≥1/2 and h_n≤x. Elsewhere h_n=x. Thus 0≤h_n(x)<1 for x<1 and h_n(1)=1. They converge uniformly to h_∞, because the upper cutoff term has sup≤1/n and the bump term has sup≤4/n². Hence u_n→u_∞ in C¹.

Let K be the closure in C¹ of their convex hull. It is compact: for any ε>0 each u_n with n sufficiently large lies within ε of u_∞, so every finite convex combination lies within ε of the convex hull of a finite list, a compact subset of a finite-dimensional space. This gives total boundedness, and K is closed in a Banach space.

Every u∈K has a probability barycenter representation

u= p_∞u_∞+Σ_{n≥4} p_n u_n,  p_j≥0, p_∞+Σp_n=1.

Indeed approximate by finite convex combinations; diagonal extraction gives coordinatewise convergence of the probabilities p_{j,n} for every finite n, with any lost mass put at ∞. Uniform C¹ convergence u_n→u_∞ ensures convergence of these barycenters in C¹: subtract u_∞, control finitely many terms by coordinate convergence, and bound all later terms by sup_{n>N}||u_n−u_∞||_{C¹}.

The local slope is h=u'≥0. For x>1/2,

(x−h(x))/(1−x)=Σ_{n≥4}p_n a_n χ_n(x).

As x↑1 this tends by dominated convergence to a=Σ p_n a_n<1. Strict inequality follows because either p_∞>0 or some finite n has positive probability with a_n<1. Choose N such that a_N>a. For all x sufficiently close to 1, χ_N(x)=1 and the right-hand side is <a_N; therefore h_N(x)<h(x). As h(x)→1, the supremum of slopes improved by u_N is exactly 1. Increases can only occur outside a terminal neighborhood of 1, where h_N is continuously and uniformly bounded below 1. Consequently

sup_{L_{u_N}<L_u} L_u = 1 > sup_{L_{u_N}>L_u} L_{u_N}.

Thus u_N is strictly tighter than u for every u∈K. No tight member exists in K.

For fixed ψ, the cap sublevel is closed in C¹ by pointwise derivative convergence, hence compact. For completeness, at threshold b≥0 the preorder v⪯_b u iff L_v≤max(L_u,b) has nested compact lower sections. Zorn's lemma yields a b-minimal map below any starting map. If b'≤b and u is b-minimal, any v⪯_{b'}u preserves b-minimality, since both slopes capped below at b agree. Applying this in descending order gives simultaneous minimality for every finite threshold set. Choose nested finite subsets enumerating a dense D⊂[0,1]; corresponding maps have a C¹-convergent subsequence in K. Its limit cannot be minimal on D: if v is tighter, choose b∈D strictly between the increased and decreased slope suprema to contradict b-minimality. Thus at least one fixed threshold's minimality fails to pass to the uniform C¹ limit.

## Consequence for Q29

This explicitly invalidates any abstract proof that needs only convexity, compactness, closed single-cap sets and arbitrarily fine finite-level minimality. The finite stress certificate from R182 characterizes failure of individual capped feasibility problems, but does not eliminate the dependence of the cap on the chosen map. The counterexample shows why such compactness cannot by itself close the common dense-threshold minimization. A positive proof for the original full extension space must use additional Euclidean geometric structure, not these abstract properties. The affine function x/2 is a tighter unconstrained competitor for each u∈K, so this proposition is not a negative solution to the actual source problem.

AI assistance contributed to the mathematical investigation and exposition. This is a written partial mathematical observation, not an end-to-end Lean proof of the original problem.
