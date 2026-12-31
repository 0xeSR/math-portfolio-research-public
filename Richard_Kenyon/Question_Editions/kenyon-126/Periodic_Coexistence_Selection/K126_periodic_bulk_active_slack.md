# K126 — disappearance of the global shift under every bulk-active periodic cap

This independently reviewed partial result extends the exact periodic factorization and the classification for c>R(a,b) in K126_periodic_inactive_wall.md and K126_periodic_boundary_active.md. It determines the fate of the microscopic translation degree of freedom for every cap; it does not determine the residual surface for c≤R(a,b), and therefore does not exclude other mechanisms of macroscopic randomness.

Fix α,β periodic, r_{x,y}=α_xβ_y<1, common period P, and boxed aspects A_n/n→a>0, B_n/n→b>0, M_n/n→c>0. The exact periodic representative is F=J+L, 0≤J≤M−L(A,B), with origin residue J0=J modP and orbit multiplicity N_M(L,J0)=max(0,1+floor((M−J0−L(A,B))/P)). Write R,G for the bulk/free residual thresholds established previously, along fixed terminal residues if necessary. We prove for every 0<c≤R(a,b),

    L(A_n,B_n)/n → c,   J/n → 0

in probability, with an exp(−κ n²) upper error probability at each fixed positive slack tolerance. Together with the previous theorem, a nondegenerate uniform global shift occurs exactly when c>G(a,b); it disappears in every other cap regime. This does not assert that the entire surface is deterministic in the bulk-active regime.

## 1. Pressure and convexity in cap

For fixed a,b define E(c) as the minimum of the macroscopic surface energy ∫_{D_c} σ(∇H), among legal Lipschitz physical heights on the hexagonal domain D_c with its boxed boundary trace. Primary sources: Kenyon–Prause, *The genus-zero five-vertex model*, arXiv:2101.04195v3, Theorem 3.2(a) gives the periodic small-r convex surface tension, zero on the coexistence region; Theorem 4.1 cites the limit shape variational principle. The underlying theorem of Lammers–Tassy, *Macroscopic behavior of Lipschitz random surfaces*, arXiv:2004.15025, Theorem 4.10 explicitly includes the absolute pressure limit −n⁻² log Z→the minimum surface energy, in addition to probability concentration. Their Definition 4.6 gives the good integer boundary criterion: lower and upper Lipschitz extensions must differ in the interior, true for boxed hexagons of strictly positive a,b,c. Indeed their respective obstacle values are max(0,x−a,y−b) and min(c,x,y), strictly ordered at every interior point. Approximation by the legal rounded lattice boxes meets their integer good-approximation hypothesis. Their Theorem 4.13 gives bounded continuity of σ on the closed triangle. The potential has finite range and the stated periodic translation group. For this free-endpoint convention one may append fixed incoming east-direction stubs outside each southeastern endpoint and fixed outgoing west-direction stubs outside northwestern endpoints, all disjoint; this converts to fixed incoming/outgoing exterior boundary data with O(n) extra local factors uniformly bounded above and below and a lattice collar of bounded width. Thus it does not affect the normalized logarithmic partition limit. This is the same boundary-extension argument as in the original K126 homogeneous manuscript. The exact deterministic prefactor ∏_{k=1}^{M}α_{A+k}β_{B+k} from the representative identity likewise has logarithm O(n). Consequently

    −n⁻² log Z̃(A_n,B_n,M_n) → E(c),

where Z̃ is the partition function with that prefactor divided out. This uses the absolute pressure theorem, not merely concentration on minimizers. σ is nonnegative since it is convex and identically zero on a nonempty open coexistence region, and the pure straight slopes (1,0),(0,1) lie in its zero set.

**Claim: E(c) is convex in c.** First, for any Lipschitz nondecreasing array F on the fixed rectangle Q=[0,a]×[0,b], with range in [0,c], its physical projection H has energy

    ∫_Q τ(F_i,F_j) di dj,
    τ(u,v)=(1+u+v)σ(u/(1+u+v),v/(1+u+v)).

The map (i,j)→(i+F,j+F) is injective and bi-Lipschitz onto its image (it preserves i−j and its restriction along each diagonal has slope at least one). The Jacobian and slope transformation give the displayed perspective identity on that image. Outside the image the projected solution is necessarily clipped to one of the obstacle values; this follows by continuity and monotonicity along each diagonal of the rectangle. If H equals 0 at such a point, then its projected coordinates (x,y) are in Q, and equality in the threshold is required, so it actually lies in the image; similarly H=c requires (x−c,y−c) in Q with F=c, again in the image. Hence only the straight obstacle facets H=x,y,x−a,y−b remain outside the image; each has slope (1,0) or (0,1) and zero energy. The formula follows. The perspective τ is convex on the positive quadrant by convexity of σ.

We need approximate arbitrary minimizers, not just ones whose inverse arrays are Lipschitz. For any legal physical H on D_c, write s=H_x,t=H_y, 0≤s,t,s+t≤1, and let

    T_ε(x,y)=(x−(1−ε)H(x,y),y−(1−ε)H(x,y)), 0<ε<1.

It preserves x−y, is strictly increasing along each diagonal with derivative ≥ε, and has a Lipschitz inverse. One can see global bi-Lipschitz control by using the difference coordinate and either original coordinate, extending the directed Lipschitz height if needed; variation across difference coordinates is Lipschitz, and the inverse along each fixed diagonal has Lipschitz constant 1/ε. Its action on the boundary is explicit from the boxed boundary trace: the six vertices map to (0,0),(a,0),(a+εc,εc),(a+εc,b+εc),(εc,b+εc),(0,b), and each boundary side maps to the corresponding segment. Along each fixed diagonal it maps the entire interval between boundary points to the interval between their mapped endpoints. Thus its image is exactly D_{εc}, containing the fixed rectangle Q.

Define F_ε=H∘T_ε^{-1} on Q. It is Lipschitz, monotone in both coordinates, range in [0,c]; a.e. its two derivatives on the larger image are s,t divided by 1−(1−ε)(s+t). Nonnegativity of τ allows restricting the perspective integral to Q. The area formula on the larger image gives

    ∫_Q τ(∇F_ε) ≤
       ∫_{D_c} [1+ε(s+t)] σ(s/[1+ε(s+t)],t/[1+ε(s+t)]).

The right side tends to the original energy by continuity and boundedness of σ and dominated convergence. This regularization is deliberately a shear of H before inverse projection, avoiding any regularity assumption on a possibly discontinuous limiting array.

For caps c1,c2 choose arbitrary near-minimizing H1,H2 and regularize to F1,ε,F2,ε on the common Q. For λ∈[0,1] their array convex combination is legal with cap c_λ=(1−λ)c1+λc2. The projected energy formula and convexity of τ bound its energy by the convex combination of the two regularized energies. Let ε→0 and then their near-optimal errors tend to zero. This proves

    E(c_λ) ≤ (1−λ) E(c1)+λ E(c2).

## 2. Strict pressure gap below the bulk threshold

For c′<R(a,b), the capped representative necessarily has unbounded single-source bulk inverse passage at most c′n+o(n), since all axis heights nonnegative and the actual F far corner dominates the bulk-only contribution. The speed-n² bulk lower-tail lemma in the boundary-active supplement gives probability ≤exp(−κ n²) under the unbounded representative, uniformly over origin residues. Its unbounded axis normalization and origin factor are exp(O(n)) (finite positive PF transfer products and finite origin possibilities), while N≤O(n). Hence the actual prefactor-normalized partition function at c′ is at most exp(−κ' n²), so E(c′)>0 by the absolute pressure limit.

By contrast at any inactive c0>G(a,b), the unbounded residual LLN and exact orbit normalization imply E(c0)=0: the axis/origin normalizing factors are exp(O(n)), and E N/n tends to strictly positive slack/P. Therefore for any 0<c′<c≤R(a,b)<c0, convexity gives the strict gap

    E(c) ≤ [(c0−c)/(c0−c′)] E(c′) < E(c′).

No assumption about uniqueness of the minimizing profile is needed.

## 3. Exact orbit comparison eliminates global slack

Fix 0<ε<c, and put M'_n=M_n−⌊εn⌋+P, so M'_n/n→c−ε=c′<R(a,b). On the event L(A,B)≤M_n−εn, the representative J0+L fits below M'_n, since J0≤P−1. Thus N_{M'_n}≥1 there, while N_{M_n}≤M_n/P+1=O(n), giving N_{M_n}≤O(n)N_{M'_n} on that event. The exact representative weight W(J0+L), after its deterministic endpoint prefactor is removed, depends on A,B and the periodic lists but not on M; only the orbit multiplicity depends on M. Summing over all representatives and discarding a restriction on the smaller-cap sum yields

    P_{M_n}(L(A,B)≤M_n−εn)
        ≤ O(n) Z̃(A_n,B_n,M'_n)/Z̃(A_n,B_n,M_n)
        ≤ exp(−κ_ε n²)

for all sufficiently large n, by the strict pressure gap. Since L(A,B)≤M_n and 0≤J≤M_n−L(A,B), this proves both asserted limits and the exponential slack bound. If ε≥c the corresponding large-slack event is empty or is contained in one at a smaller positive tolerance, so convergence follows for every fixed tolerance.

The proof has been independently reviewed by the continuum lane: the shear and perspective formula including clipping facets, absolute pressure theorem and boundary hypothesis, pressure strict gap, and orbit comparison all passed. Scope: this does not select the actual residual height H−J or identify conditional bulk passage laws for c≤R(a,b). It rules out only the global uniform-shift randomness mechanism in that regime; other macroscopic randomness is not excluded. No complete K126 reclassification or end-to-end Lean claim is made.
