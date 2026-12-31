# K221: no common scalar power-law Euclidean chart in any fixed finite dimension

AI-assisted written theorem extending the previous seven-point planar obstruction, not a universal impossibility for all definitions of discrete geometry. The source IPAM workshop outlook asks whether an appropriate geometry underlies arbitrary critical statistical mechanics. The existing K221 manuscript gives a positive-interaction critical four-state model with a scalar spin whose scaling two-point function is a product of two anisotropic Ising spin correlations. That model and its credited exact Ising input are retained.

## Theorem
For each finite d≥1, a finite collection of d+5 or fewer fixed macroscopic sites suffices to refute the following power-law chart hypothesis for the SAME existing K221 scalar observable, for every exponent γ>0: there are arbitrary points w_i^(n)∈R^d and arbitrary positive normalizations a_i^(n) (may depend on every chosen finite configuration and n) such that simultaneously
  E[S(v_i^(n))S(v_j^(n))]=(1+o(1)) a_i^(n)a_j^(n) |w_i^(n)−w_j^(n)|^(−γ), i≠j.
No compactness, injectivity, or smoothness hypothesis on a global embedding is used. Thus allowing a higher but fixed finite Euclidean dimension does not repair the obstruction. No statement is made for general non-Euclidean, multi-metric, or infinite-dimensional structures.

## Proof
Use the critical product-of-anisotropic-Ising scalar from the main manuscript, with exact two-point scaling
  E[S(v_i)S(v_j)]=(1+o(1))c n^(−1/2) D(z_i−z_j)^(−1/2),
  D(x,y)=((4x²+y²)(x²+4y²))^(1/4).
If the chart hypothesis holds, write p=1/(2γ)>0. Rearranging gives positive b_i^(n) with
  |w_i−w_j|=(1+o(1)) b_i b_j D(z_i−z_j)^p.
For a unit square the Euclidean Ptolemy inequality holds in any dimension: invert about one vertex and apply the triangle inequality to the remaining three (inversion gives distance |x−y|/(|x−o||y−o|)). After canceling the common product of b_i and passing to limit, the two diagonal D product is 5 and each opposite-side product is 2, giving 5^p≤2·2^p. In particular p<1.

Now include macroscopic points z_0=0 and z_i=1/i on the horizontal line for i=1,…,d+2, together with the unit square (two points overlap). There are d+5 sites in all. Use integer multiples of the common denominator so all are exact lattice rescalings. Since D restricted to the horizontal line is a constant multiple of ordinary distance, invert the assigned chart points around w_0:
  u_i=(w_i−w_0)/|w_i−w_0|².
The Euclidean inversion identity gives |u_i−u_j|=|w_i−w_j|/(|w_i−w_0||w_j−w_0|)=(1+o(1)) common factor × |i−j|^p. Translate u_1 to zero and divide by |u_2−u_1|; pairwise distances are now bounded. In fixed R^d extract a convergent subsequence with limiting points x_1,…,x_{d+2} and exact distances |x_i−x_j|=|i−j|^p.

We show that any exact Euclidean embedding of these m=d+2 snowflake distances has affine dimension m−1=d+1, a contradiction. Write α=2p∈(0,2). The number c_α>0 determined by
  |x|^α=c_α ∫_0^∞ (1−cos(tx)) t^(−1−α)dt
is finite and positive at x=1 (near zero the integrand is O(t^(1−α)); at infinity it is bounded by 2 t^(−1−α)). The formula for other x follows by scaling. For any nonzero real coefficients c_1,…,c_m summing to zero, finite interchange and this identity give
  Σ_{i,j} c_i c_j |i−j|^α = −c_α ∫_0^∞ |Σ_i c_i e^(iti)|² t^(−1−α) dt < 0.
The strict inequality follows because the finite trigonometric polynomial is not identically zero (integrate against e^(−iti) over a period to recover each coefficient), and continuity gives positivity on some open interval. For Euclidean points, on the other hand,
  Σ_{i,j} c_i c_j |x_i−x_j|² = −2|Σ_i c_i x_i|².
An affine dependence among m points in R^d provides a nonzero such c with Σ_i c_i x_i=0. This contradicts strict negative type. Hence the hypothesized chart is impossible. All constants and dimension counts are explicit; no special theorem on metric embeddings is required beyond Euclidean Ptolemy, proved above, and the elementary integral formula.

## Scope and attribution
The prior K221 model (two independent anisotropic critical Ising layers bundled into a scalar observable and its positive finite-state nearest-neighbor implementation) and its cited scaling theorem are inputs. The strict-negative-type identity is classical (Schoenberg's snowflake embedding criterion); the contribution is its application to exclude every fixed finite-dimensional Euclidean power-law chart with arbitrary pointwise amplitudes, not a novelty claim for negative-type metric theory. In particular we do not claim that no geometry of any kind underlies critical models; the original informal source remains open under other definitions. A written proof with internal mathematical checks; no new principal Lean formalization.
