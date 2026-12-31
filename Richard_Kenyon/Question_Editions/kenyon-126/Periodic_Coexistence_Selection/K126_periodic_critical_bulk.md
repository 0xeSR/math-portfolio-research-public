# K126 — deterministic critical bulk wall c=R(a,b), including R<G

This independently reviewed supplement extends the full periodic profile theorem of K126_periodic_boundary_active.md from c>R(a,b) to c=R(a,b). It uses the exact periodic representative, axis PF pressure and explicit R from the preceding supplements. Only the strictly bulk-active regime c<R(a,b) remains unresolved as regards the full limiting residual surface. The primary question remains partial in that broad scope.

## Theorem

For any positive periodic α,β with r=αβ<1, any positive a,b, and any integer approximating boxed aspect ratios with M_n/n→c=R(a,b), under the exact free-endpoint microscopic weights the physical height converges uniformly in probability to a deterministic profile. Its residual shape is the same obstacle/axis-exit formula as in the boundary-active theorem, now with φ_x(z)=R(a,b)−R(a−z,b), φ_y(z)=R(a,b)−R(a,b−z). If an unconstrained axis line fits its obstacle it remains unchanged; otherwise the constrained axis follows the convex obstacle from its initial tangent until the derivative attains the unconstrained axis speed, then follows that supporting line. In particular the result includes R<G and every sequence of o(n) cap rounding errors, and does not rely on the affine free-wall squeeze (though when R=G the two proofs agree).

## 1. Reference conditioning at no speed-n² cost

Fix an origin representative J0∈{0,…,P−1}, and use the unbounded representative law from the previous proofs, with its independently sampled horizontal and vertical axes and physical Bernoulli field. Define the reference cap event B_n to be that the bulk-only array with both axes identically J0 fits the actual cap M_n. This is an event of the Bernoulli field alone. The actual capped representative orbit count N is supported on B_n, since the first-failure maps and their maximum recursion are increasing in the axis heights and every allowed height is ≥J0.

We show P(B_n)=exp(−o(n²)) uniformly in J0. Work on an inner array rectangle shortened by any fixed factor 1−δ in both dimensions, using the same reference axes. Its far value divided by n converges to (1−δ)R(a,b)<c by the bulk LLN; the one-cell axis/entry offsets do not affect this limit. Continue the reference recursion on the outer strips by forcing immediate failure at each additional bulk cell, so its output equals the maximum of its two predecessors and the final far value equals the inner far value. Each such immediate failure, conditional on all previously queried Bernoulli sites, has probability at least 1−p_max>0 because actual queries never reuse sites. The outer strips contain O(δ n²)+o(n²) cells. Their joint forced-failure probability is at least exp(−Cδ n²−o(n²)), and the typical inner rectangle already fits M_n. Let δ↓0 after taking the limit. This yields the assertion even when M_n−cn=o(n) is negative. All phases are finite and the bound is uniform.

We now work with the base law conditioned on B_n, keeping both axes independent of that field. The bulk upper LLN persists under B_n by the product Harris inequality: B_n is decreasing in Bernoulli successes while upper failures are increasing. The bulk lower failures at fixed positive tolerance have probability exp(−κ n²) before conditioning; dividing by P(B_n)=exp(−o(n²)) preserves this bound at a smaller exponent. Thus under this conditional base law the same deterministic bulk R estimates used in the boundary-active proof hold. The actual representative law is this base law tilted by N, since N vanishes outside B_n.

For clarity, its upper bulk tails can also be bounded directly under the full tilted law by the same conditional-on-axes product Harris argument with N as in the boundary-active proof; no association claim for the already B_n-conditioned field is needed.

## 2. The touching-origin obstacles and their rate minimizers

The axis cap obstacles are again

    φ_x(z)=c−R(a−z,b),   φ_y(z)=c−R(a,b−z).

Now φ(0)=0 rather than positive. Both are continuous convex increasing, and have a positive finite initial right derivative. To justify the latter, use the explicit R infimum. At positive dimensions (a,b), its inverse root h>0 has d(a+h,b+h)=h<min(a+h,b+h), so its physical characteristic parameter is finite and unique. The R envelope therefore has a finite unique minimizing parameter at (a,b); near that point the envelope parameters remain in a compact interior interval, since the coefficient of y diverges as parameter→0 and that of x diverges as parameter→∞ while both coordinates stay positive. Differentiating the unique linear envelope gives positive derivatives R_x,R_y, the two positive characteristic coefficients. In particular φ'_+(0)>0 and φ(z)>0 for every z>0.

The axis rate minimization of the previous proof extends without change: any feasible weak measure has h(z)≤φ(z) on z<a (or b) and the terminal left constraint, and deleting singular mass strictly decreases its cost while preserving constraints. Among AC profiles the unique minimizer is the feasible unconstrained line Uz if applicable; otherwise the tangent strategy previously proved has initial contact t0=0, and v=φ'_+(0)=inf_{z>0}φ(z)/z>0. Follow φ while its slopes remain ≤U, then the supporting line of slope U, if that slope is reached. The slopes lie in a compact positive interval, and the identical integration-by-parts proof with I'(h*')≤0 increasing and its derivative supported on the contact set proves strict uniqueness. The rate prefactors and residue independence are the same as in the boundary-active proof.

## 3. Relative speed-n normalization despite zero obstacle at origin

The only change in the lower-rate argument is that uniform strictly positive feasibility margin cannot hold at the origin. We handle this by forcing **both axis increment sequences to be exactly zero for their first δn cells**, for a fixed small δ>0. Such a prefix has probability at least exp(−Cδ n) under each unbounded normalized axis law: every zero-increment transition has a positive weight bounded away from zero over the finite phases/residues, and the suffix partition vector components are uniformly comparable by the positive-matrix PF comparisons. Dividing by the original prefix/suffix normalization changes only an exp(O(δ n)) factor. This can be checked equally by comparing the diagonal zero-transition product directly to the ordinary bounded untitled product over the prefix. Conditional on that prefix, the suffix axis law is the usual finite product starting at its fixed residue and absolute phase, so all the block tilt estimates hold uniformly.

Every zero-prefix exit is automatically compatible with the exact reference cap B_n: the contribution starting at that cell with height J0 is among (or dominated by) the exits already used by the reference bulk-only array. Thus no approximate height margin is needed there, including at microscopic rounding.

For the subsequent suffix use the target, on each corresponding axis interval [0,L],

    h̃(z)=0 for 0≤z≤δ,
    h̃(z)=(1−η) h*(z−δ) for δ<z≤L,

where δ is smaller than both axis lengths and η>0. For z≥δ, monotonicity of the obstacle and feasibility of h* give

    φ(z)−h̃(z) ≥ φ(z)−(1−η)φ(z−δ) ≥ η φ(z) ≥ η φ(δ)>0.

The actual margin is therefore uniform on the nonzero suffix, regardless of the rate of M_n/n→c. Approximate this positive-slope suffix by fine fixed polygonal block slopes; as in the previous proof, finite block PF exponential tilts put the axis in a uniform neighborhood at rate at most its integral I cost plus arbitrarily small error. Because these suffix errors can be chosen below the fixed margin and the conditional bulk upper estimates are uniform over bounded-window sources, all subsequent exits satisfy the cap exactly for large n on the upper-good event. This includes degenerate exit dimensions by the earlier upper bound. The conditional field law is independent of the axes before reweighting by N, so its upper-good probability tends to one on these axis events. The orbit factor N≥1 on this cap event; no macroscopic slack lower bound is needed at exponential speed n.

The zero-prefix cost is O(δ n). As δ,η↓0, the rates of the suffix targets converge to the optimum rates, using the positive bounded slopes and continuity of I there. Consequently, writing expectation under the independent axes and the field conditioned on B_n,

    liminf n^−1 log E[N|B_n] ≥ −[J_x(h_x*')+J_y(h_y*')].

All constants are uniform over origin residues. This is the critical analogue of the strict-margin denominator estimate, now relative to the reference cap rather than the unconditional field.

## 4. Axis concentration and full surface

Under the reference conditional base the axes are still independent with the identical PF rates. Under the actual cap they have bounded total height variation. Bulk lower-error events cost exp(−κn²) under the reference conditional field and remain negligible after N≤O(n) and the relative denominator of §3. Thus any subsequential capped weak axis profile must obey the above obstacle constraints at positive-width interior exits exactly as in the boundary-active proof. Off a neighborhood of the unique minimizing pair, weak compactness, lower semicontinuity, and strict uniqueness give a positive rate gap. Finite Chernoff covers then bound the bad numerator at a strictly larger rate than the denominator, with the negligible exp(−κn²) lower-bulk exceptions removed. The same tolerance/compactness argument works here because the obstacles are continuous even at the now-touching origin. Hence the two axis cumulative profiles converge uniformly to h_x*,h_y*.

The conditional bulk upper and lower estimates give the deterministic interior residual shape

    G_*(x,y)=max {
      max_{0≤z≤x} [h_x*(z)+R(x−z,y)],
      max_{0≤z≤y} [h_y*(z)+R(x,y−z)]
    }.

In particular G_*(a,b)≤c by the obstacle constraints and ≥R(a,b)=c by the zero exit, hence Lfar/n→c and J/n→0. The same clipped physical projection and Lipschitz compactness used in the other regimes gives uniform convergence in probability to the deterministic projected profile. All origin-residue components have the same limiting result.

Independent second review by the continuum research lane passed the reference-cap probability estimate, conditional Harris and speed-n² lower estimates, zero-prefix exact compatibility, strict suffix feasibility, uniform phase/residue tilts, relative normalizing rate, and the resulting concentration proof. This extends the full periodic free-endpoint profile classification to every c≥R(a,b). Strictly bulk-active c<R(a,b) still has vanishing origin shift by the pressure-gap theorem, but its residual shape and possible other macroscopic randomness are not resolved here.
