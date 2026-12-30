# R195 — independent stationary cap audit and additional identities

Scope: planar convex peeling on a periodic parabola of period L, with fresh Poisson marks each step, and limiting ordinary v=1/alpha_2 as L→∞ via the manuscript's period approximation. No determination of equality to .75 is made.

## Exact checks

For slope s, the representative x nearest s among copies x+kL minimizes h(x+kL)−s(x+kL): the difference between consecutive copies is L(x−s)+L²/2. Thus all caps are confined to I_s=[s−L/2,s+L/2]. For cap height parameter t above the old minimum intercept, let A=A(s,t) be its area and ℓ=∂_t A the interval width. The conditional first-contact area is Exp(1), since absence of a mark in the cap has probability exp(−A). The mean support-height rise is ∫exp(−A)dt=E_exp[1/ℓ]. Spatial mean dual and primal one-step stationary drifts agree by telescoping: their heights differ from the same vertical normalization by at most the bounded periodic residual oscillation. This does not assume they coincide for every realization or that the dual shape law is the same as the primal one.

For two distinct orbit contacts x<y in I_s, change the two vertical coordinates to their line slope and intercept. The Jacobian is y−x; the void probability is exp(−A); integrate over ordered endpoints inside the cap interval to get ℓ³/6. This is one count per slope period for each distinct-orbit lower edge. A nearest-copy endpoint tie for distinct-orbit pair slope has probability zero by continuity of one independent mark. If a same-orbit edge connects x and x+L, then no other orbit is exposed, since any other exposed orbit has a translate strictly between these two points. Thus exactly one same-orbit edge per period iff the number n of exposed orbits is one. Summing expected edge count and using db=dA/ℓ proves E ℓ²=6(E n/L−P(n=1)/L). Weighting each edge by length changes integral ℓ³/6 to ℓ⁴/12; total edge length is L, so Eℓ³=12(1−P(n=1)).

To identify E n/L with mean height drift v_L, do not assume that Poisson intensity equals expected random stopping-area count. Use the insertion identity: an added point becomes exposed if and only if it lies strictly below the old sampled hull (except zero-measure boundary ties); a lower point is exposed by lowering a support line through the query's original hull to its height. Integrating this event over the marked domain yields expected area rise in one period. This proves the conditional Efron identity, then v_L=E n/L under centered stationarity.

## Fixed-area cap differential identities

On an unclipped cap, let a,b be endpoints, ℓ=b−a, midpoint m=(a+b)/2, slopes u=h'(b)−s>0 and z=s−h'(a)>0, and define w=m−s. The fixed-area intercept B satisfies B_s=−m and B_A=1/ℓ. Hence endpoint slopes in the parameter s are b_s=ℓ/(2u), a_s=ℓ/(2z). The relations are

  m_s = ℓ²ℓ_A/4 = (ℓ³)_A/12,
  ℓ_s = ℓ² m_A,
  w_A = −∂_s(1/ℓ).

They hold almost everywhere and integrate across piecewise-linear cells; finite nearest-copy clipping is simpler than one-sided clipping: h(s+L/2)−s(s+L/2)=h(s−L/2)−s(s−L/2), so either the cap is interior or both endpoints clip simultaneously. In the latter case ℓ=L and m=s, hence m_s=1≥ℓ²ℓ_A/4=0. By slope-period averaging m_s has mean one, hence E_s ℓ³(A)≤12 A; equality for the unbounded unclipped model under integrability. This strengthens the integrated Exp-area moment to a pointwise area constraint. It can be used with an area-dependent positive cubic multiplier in the existing wedge optimization.

Attempted slope-variance route in unclipped stationary model: integration by parts in s gives
  d_A E_s w² = (1/4)d_A E_sℓ² − 2E_s(1/ℓ).
At exponential A, geometric midpoint smoothing decreases slope displacement variance by v/2 when Eℓ²=6v. The support point at first contact is uniform over the cap interval conditional on A and s, so stationarity of displacement variance gives exactly the reverse noise variance Eℓ²/12=v/2. Thus this second-moment identity is tautological given the preceding two identities, not a new constraint. Higher moments involve unknown w–ℓ correlations (for example quartic gives E[w²(2ℓ²−12/ℓ)] = E[3ℓ−ℓ⁴/5] in unclipped stationary model). No rigorous sign exploitation found.

## Open gap

The universal cap moments, even pointwise third moment upper bound, and current wedge comparison do not prove v≠.75. The first verified strict lower bound from collaborating agent is v≥.679, still insufficient; numerical v≈.752 is not a certificate. To obtain the desired strict sign needs a sharper stationary cap/jump distribution relation, a tractable rigorous finite-scale enclosure with error <0.002, or a new comparison process. No claim of full original answer is justified.
