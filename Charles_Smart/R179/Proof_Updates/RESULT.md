# R179 strengthened full differentiable-fan theorem (Smart Q5.2)

## Exact scope

Theorem. Let U be bounded open in R^n. Let f be scalar infinity-harmonic in U, Lipschitz on its closure. Let b,c:U→R^m be differentiable at every interior point, |b|=1, with Db Df=Dc Df=0. Put u=fb+c, assume u Lipschitz on the closure and ||Du||op=|Df| everywhere. Then u is tight (Sheffield–Smart's original local slope ordering). No C^1 regularity, continuous gradients, or assumed flow curves are needed. This is the differentiable version of Proposition 3.4 in Sheffield–Smart [1]; the nonsmooth scalar f in Question 5.2 is everywhere differentiable by Evans–Smart [2]. A merely Lipschitz b,c with only almost-everywhere tangency is not asserted to suffice. In differentiable setting the local slope identity holds automatically from the operator norm equality; hence the source's principal-direction dominance can be read as the stated equality assuming differential tangency. Ties in the top direction are also allowed.

Proof. Write Lw(x)=lim_{r↓0} Lip(w;U∩B_r(x)). This is upper semicontinuous for locally Lipschitz w. Let q=|Df|. By comparison from above with cones on a punctured interior ball, the sphere slope S^+_δ(y)=(max_{|z-y|=δ} f(z)-f(y))/δ is at least q(y); as δ→0 it converges to q(y) by differentiability. For nearby y→x, the same fixed radius δ works and the sphere slope is continuous in its center (uniform continuity of f on a compact neighborhood). Thus limsup q(y)≤S^+_δ(x); let δ→0 to obtain USC of q. For each small ball, the mean-value inequality bounds its Lipschitz constant by the supremum of derivative norms within the ball, for scalar and Euclidean vector functions (apply the one-dimensional mean-value theorem to the scalar projection along the output secant). It follows that Lf=q=Lu, including at q=0.

Suppose v is tighter, with the same boundary data. Let M=sup{Lv(y):Lv(y)>Lu(y)}, with 0 for the empty set. There is x0∈U with a=q(x0)>M and Lv(x0)<a. Fix 0<η<1 and r>0, with B_r(x0) contained in U, such that Lip(v;B_r(x0))≤(1−η)a and dist(x0,∂U)>r. Set T=ar/2. The oscillation W of f on the compact closure is finite, as is F=||f||∞.

For each ε>0 and sign σ∈{+1,−1}, define Δ(y)=σ(f(y)−f(x0)). Call y∈U admissible if
  (i) Δ≥0 and a|y−x0|≤Δ,
  (ii) q(y)≥a,
  (iii) |b(y)−b(x0)|+|c(y)−c(x0)|≤εΔ,
  (iv) |v(y)−v(x0)|≤(1+ε)Δ−η min(Δ,T).
The initial point is admissible. Take the compact closure of this nonempty set in the compact closure of U. Let z maximize Δ there. If z∈U, all four conditions persist at z by continuity and USC of q, so z is admissible.

We show that every interior admissible point y has an admissible point with strictly larger Δ. Put h=σf and choose a sufficiently small δ>0. Let y' maximize h on the sphere of radius δ about y. Comparison with the cone centered at y gives h(w)≤h(y)+s|w−y| throughout that ball, where s=(h(y')−h(y))/δ≥q(y)≥a. Equality at y' and the inward radial derivative imply Dh(y')·(y'−y)/δ≥s, so q(y')≥q(y). If ν=(y'−y)/δ, differentiability at y yields s=Dh(y)·ν+o(1). Since s≥q(y)>0 and ν unit, ν→Dh(y)/q(y) as δ→0, irrespective of sphere-maximizer choice. Differential tangency and differentiability of b,c at y now give |b(y')−b(y)|+|c(y')−c(y)|=o(δ). With t=Δ(y')−Δ(y)=sδ≥aδ, choose δ small enough to make that drift at most εt. The displacement bound is also preserved by the triangle inequality.

For (iv), if Δ(y)<T, the displacement bound places y within B_{r/2}(x0); choose δ small enough that y'∈B_r. Then |v(y')−v(y)|≤(1−η)aδ≤(1−η)t. Since min(Δ+t,T)−min(Δ,T)≤t, the old variation budget implies the new one. If Δ(y)≥T, then Lu(y)=q(y)≥a>M, so Lv(y)≤Lu(y) by the definition of M. Choose δ small enough that |v(y')−v(y)|≤(q(y)+εa)δ≤(1+ε)t. Here the capped penalty is constant, and (iv) follows again. Hence y' is admissible, with Δ increased strictly. This contradicts interior maximality of z.

Consequently for each sign there is z_σ∈∂U in the closure of the admissible points. Since its distance from x0 is at least r, Δ_σ≥ar>T by (i). Condition (iv) extends by continuity of v and f, and gives
  |v(z_σ)−v(x0)|≤(1+ε)Δ_σ−ηT.
Although b,c need not extend continuously to the boundary, (iii) and u=fb+c along interior sequences, with continuity of u and f, imply
  |u(z_σ)−(f(z_σ)b(x0)+c(x0))|≤(F+1) εΔ_σ.
Since |b(x0)|=1, the triangle inequality yields
  |u(z_+)−u(z_−)|≥Δ_++Δ_−−(F+1)ε(Δ_++Δ_−).
On the boundary v=u, and the sum of the two variation upper bounds gives
  2ηT≤(F+2)ε(Δ_++Δ_−)≤(F+2)εW.
The parameters η,T,W,F are independent of ε. Taking ε→0 contradicts ηT>0. QED.

This proof uses no regularity of the gradient field beyond pointwise differentiability and the standard cone comparison property. The compact closed endpoint-budget set replaces any appeal to continuous gradient trajectories or propagation through a Zeno sequence.

## Product theorem (different direct proof, arbitrary scalar f)

Let V⊂R^n×R^k be bounded open, k≥1, projection contained in the domain of the Lipschitz scalar infinity-harmonic f (with continuous Lipschitz extension to all projected closure points). Then U(x,w)=(f(x),λw), λ>0, is tight for any such V. Its local slope is exactly L_U(x,w)=max(L_f(x),λ), by restricting horizontally and vertically for the lower bound and using orthogonality plus the local Lipschitz estimate for f for the upper bound.

Suppose v tighter, choose (x0,w0) with Lv<LU and LU>M as above. If LU=λ, take the connected component through w0 of a vertical straight line in V with x=x0. Its finite endpoints are in ∂V, and the slope of U is exactly λ throughout its interior. Since λ>M, along this segment Lv≤λ. The strict decrease at (x0,w0) gives a subinterval with a strict bound λ−δ via USC/local Lipschitz, so the endpoint distance of v is strictly less than λ times the segment length (using local-Lipschitz patching; equivalently integrate the Lipschitz restriction). Boundary agreement contradicts the exact distance for U.

Otherwise LU=Lf(x0)>max(M,λ). Let H={x:(x,w0)∈V}. H is bounded open and contains x0. Each x∈∂H has (x,w0)∈∂V, by taking a sequence in H and noting that interior V would imply interior H. Define h=P_1 v(x,w0). This scalar Lipschitz function equals f on ∂H and has L_h(x)≤L_v(x,w0) by restriction and the 1-Lipschitz coordinate projection. In particular L_h(x0)<L_f(x0). At every scalar-slope increase point with L_h(x)>max(M,λ) and L_h(x)>L_f(x), we would have L_v(x,w0)≥L_h(x)>max(L_f(x),λ)=L_U(x,w0) and L_v(x,w0)>M, contrary to M. Thus all scalar-slope increases have magnitude ≤max(M,λ), while the chosen scalar-slope decrease occurs at slope >max(M,λ). This makes h tighter than f on H, contradicting the classical scalar tightness theorem (equivalent to scalar AMLE). QED.

The product argument allows λ-dominant or tied regions without assuming inf |Df|>λ. It handles all dimensions and arbitrary open V, not just Cartesian domains. Scalar tightness is prior art: Sheffield–Smart [1], section 1.4 and references to Crandall–Evans; see also Wang–Yu [3] for direct attribution.

## Formal scope

R179AdaptiveBudget.lean proves cap arithmetic, exact additive preservation of all four scalar budgets under a valid local step (the slope condition is in the analytic step interface), compact-maximizer exit, strict-loss region, boundary saturation, two-endpoint contradiction for an arbitrarily small positive parameter, and integrated adaptive_fan_impossible under explicit compactness/metric/step hypotheses. product_horizontal verifies the scalar slope threshold reduction. These are generic ordered-field theorems, not merely finite instances. The ordinary real metric topology, Euclidean mean-value estimates, standard cone comparison, prior Evans–Smart differentiability, actual metric triangle inequalities, analytic tiny-step realization, and classical scalar tightness are written inputs and are not represented as a fully kernel-checked real theorem. Existing R179 path/product/Aronsson modules are separate formalizations. This strengthens the actual principal written result; independent historical priority remains unconfirmed.

## Sources

[1] Sheffield, S.; Smart, C. K. Vector-valued optimal Lipschitz extensions. Comm. Pure Appl. Math. 65 (2012), 128–154. https://arxiv.org/pdf/1006.1741 (Prop 3.4, Question 5.2, §1.4).
[2] Evans, L. C.; Smart, C. K. Everywhere differentiability of infinity harmonic functions. Calc. Var. Partial Differential Equations 42 (2011), 289–299. https://doi.org/10.1007/s00526-010-0388-1.
[3] Wang, C.; Yu, Y. (2012), boundary regularity paper, https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/2012/0019/0004/MRL-2012-0019-0004-a007.pdf (discussion of scalar Aronsson tightness property and cone slopes). Classical cone comparison: Crandall, Evans, Gariepy, Optimal Lipschitz extensions and the infinity Laplacian, Calc. Var. PDE 13 (2001), 123–139.
