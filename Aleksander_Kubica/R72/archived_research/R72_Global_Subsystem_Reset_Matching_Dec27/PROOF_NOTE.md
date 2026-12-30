# Matching entropy threshold for a nonunital, non-entanglement-breaking subsystem-reset channel under global Haar layers
Private R72 follow-up, 27 December 2026. This gives matching strict converse/achievability for a concrete nonunital family over arbitrary fixed numbers of global layers, especially regimes where no single or pair of random logical channels forgets. Gate depth counts full global Haar macrosteps, not elementary local depth. Prior random-channel/expander evidence credited; no historical or field-level novelty claim.

## Statement
Fix integers k,m≥2, local d=km, split each physical system into logical C^k and auxiliary C^m. Fixed local CPTP noise N(X)=Tr_aux X ⊗ |0><0|_aux preserves an entire k-level quantum subsystem and resets the other to a pure state. Thus nonunital and non-EB. On n sites interleave t=q+1 layers of N^⊗n and independent global Haar unitaries (first preunitary V arbitrary). Write g_n=min_ω ½||realized Φ_t−R_ω||diamond. Then for every fixed integer q≥0:

  q ln m < 2 ln k  ⇒  g_n→1 in probability;
  q ln m > 2 ln k  ⇒  ½||Φ_t−R_{τ_k^⊗n⊗|0><0|^⊗n}||diamond→0 in probability.

Thus exact threshold in number of **additional** globally scrambling layers, including q≥3 when m≤k. Critical equality q ln m=2 ln k is not resolved here. Upper in fact arises from a CP-order upper bound of logical Choi relative to depolarizer even before tensoring reset auxiliaries. Lower holds against arbitrary comparator, not just tracial-output one. These conclusions do not depend on local gate geometry or suggest a constant-depth physically local implementation.

## 1. Reduction to independent Haar-Stinespring logical channels
Put K=k^n, M=m^n. The first reset leaves logical arbitrary joint state with reference and auxiliary fixed pure; latter range is a K-dimensional subspace of physical KM-dimension. Every later global Haar U restricted to that fixed subspace is a Haar-distributed isometry W:C^K→C^K⊗C^M (uniform on Stiefel manifold). Tracing auxiliary and resetting it produces the logical channel L(X)=Tr_aux W X W† followed by pure ancillary output. Gates independent imply independent logical random channels L_1,...,L_q. Hence upper for logical composition L_q...L_1 from τ_K replacer implies physical complete upper by CPTP composition with first reset/preunitary and pure auxiliary append. For q=0 logical input preserved, and lower immediate. For q≥1 strict lower also follows from earlier audited `GLOBAL_HAAR_ENTROPY_CONVERSE.md`: for local N, H_B=S(N(I/d))=ln k and H_E=S(J_N)=ln m (Choi is Bell_k⊗tracial m reference⊗pure auxiliary). If q ln m<2 ln k, then ln m<2 ln k, so Γ_t=ln m+q min(ln m,2ln k)=(q+1)ln m<ln d+H_B=ln m+2ln k. Thus min-replacer complete distance→1 by that theorem. (A simpler rank test gives same strict lower for the fixed tracial-output comparator, but not automatically min over all comparators.)

We prove upper below via Gaussian matrix concentration. This argument is also a general bound for composition of q independent square Haar-Stinespring channels with dimensions K,M→∞ whenever K²(log K)^q/M^q→0 and q fixed, with Gaussian exceptional probabilities controlled as below.

## 2. Gaussian Kraus representation and high-probability elementary bounds
For each logical Haar-Stinespring channel, take independent K×K complex Gaussian matrices G_i, i=1,...,M, entries mean0 and E|entry|²=1/(K M). Stack vertically into H of dimensions KM×K. Then S=H†H=Σ_i G_i†G_i is positive definite almost surely. The normalized isometry H S^(-1/2) is Haar-Stiefel, by left-unitary invariance of Gaussian law and uniqueness of invariant probability on transitive Stiefel manifold. Its Kraus operators are G_i S^(-1/2), exactly CPTP. Let Gaussian CP map T(X)=Σ_i G_i X G_i† (not necessarily TP), and actual L=T∘(X↦S^(-1/2) X S^(-1/2)).

With probability at least 1−C(1+M)e^(−cK), for absolute sufficiently large C,c>0 and all large M,

  ||S−I||∞≤C/√M,  ||T(I)−I||∞≤C/√M,  max_i ||G_i||∞≤C/√M.

Here is an elementary proof. For fixed unit v, ||Hv||² is mean of KM iid exponential variables of mean1 (complex Gaussian squared moduli), so for 0<a<1 its deviation from1 has tail≤2 exp(−c_0 KM a²) by Chernoff (expand −ln(1−t) or use elementary exponential mgf). A Euclidean 1/4-net of complex K sphere has size≤9^(2K); for Hermitian X, ||X||∞≤2 max_net |v†Xv| because each maximizing vector can be approximated with cross error≤2η||X||. Choose a=C_0/√M large enough constant times1/√M, then union bound gives e^(−cK) and asserted norm. Horizontal stack of G_i is K×KM same independent entries, so T(I) is its output Gram, giving identical estimate. For each square G_i, fixed v squared norm has mean1/M and M||G_i v||² is average of K independent exponentials, with high constant threshold tail≤exp(−c_1 C_1 K) by same Chernoff. Net and union over i gives the claimed maximum. In the regime K=k^n, M=m^n, M e^(−cK)→0 superexponentially. Functional calculus then yields ||Δ||∞≤C/√M for Δ=S^(-1/2)−I and ||T(I)||∞≤2 on this event.

## 3. Conditional normalized-Choi max eigenvalue recurrence
Let Y be any fixed normalized Choi density of a CPTP map K→K, so Y_R=Tr_B Y=I_R/K and trace1. It may arise from previous random channels, independent of current G. Write L0=K²||Y||∞≥1. For each G_i define PSD matrix X_i=(G_i⊗I)Y(G_i†⊗I). Then E Σ_i X_i = I_B/K⊗Y_R=I/(K²).

We compute a conditional second-moment bound via Gaussian Wick pairings. In system block matrix Y_{ab} on R,

  (X_i)_{uv}=Σ_{ab} (G_i)_{ua} overline[(G_i)_{vb}] Y_{ab}.

For (X_i²)_{uw}, sum v, a,b,c,d of product G_{ua} \bar G_{vb} G_{vc} \bar G_{wd} Y_{ab}Y_{cd}. Complex centered Gaussian pairings give only two contributions: first pair G_{ua} with \bar G_{vb} and G_{vc} with \bar G_{wd}, imposing u=v=w,a=b,c=d and term Y_R²; second pair G_{ua} with \bar G_{wd} and G_{vc} with \bar G_{vb}, imposing u=w,a=d,c=b and free v summation K, term K Σ_{ab}Y_{ab}Y_{ba}=K Tr_B Y². Both coefficient (KM)^(-2). Thus exactly

  E X_i²= I_B ⊗ [Y_R²/(K² M²)+ Tr_B(Y²)/(K M²)].

Since Y²≤||Y||∞Y, Y_R=I/K,

  ||Σ_i E X_i²||∞ ≤1/(K^4 M)+||Y||∞/(K² M) ≤2||Y||∞/(K² M).

To invoke bounded matrix Bernstein rigorously, truncate X_i^#=X_i 1_{||G_i||∞≤C/√M}. These remain independent PSD with ||X_i^#||∞≤C²||Y||∞/M. Their mean sum≤I/K² in PSD order (positive truncation). Their centered Hermitian deviations have norm≤C²||Y||∞/M (difference of two PSD operators in same [0,R I] interval) and total variance matrix ≤Σ E (X_i^#)² ≤ Σ E X_i². Hermitian matrix Bernstein (dimension K²) therefore gives, for x>0,

  λ_max(Σ_i X_i^#) ≤ K^-2 + C'[ sqrt(||Y||∞ x/(K² M)) + ||Y||∞ x/M ]

except probability K² e^-x, with adjusted absolute constant. On event that all G_i norm bounds hold, truncated sum equals Gaussian output (T⊗id)(Y). Thus conditional on any fixed previous Y, after multiplying by K²,

  K²||(T⊗id)(Y)||∞ ≤ 1+C'[ sqrt(L0 x/M)+ L0 x/M ].

The event probability bound is uniform over Y; conditioning on previous channel history and integrating preserves it. We use matrix Bernstein in standard upper-tail form P[λ_max sum≥√(2vx)+2Rx/3]≤dim e^-x, from Tropp's matrix concentration results.

## 4. Exact Haar normalization does not lose the sharp threshold exponent
The current L uses input multiplication by S^(-1/2)=I+Δ, and S depends on the same G_i, so one cannot simply apply conditional Gaussian moment to normalized input as if independent. Instead for any positive Y and η>0, the operator Cauchy inequality gives

  ((I+Δ)⊗I)Y((I+Δ)⊗I) ≤ (1+η)Y+(1+η^-1)(Δ⊗I)Y(Δ⊗I)
  ≤ (1+η)Y+(1+η^-1)||Y||∞||Δ||∞² I.

First inequality follows from positivity of (√η I−η^-1/2 Δ)Y(√η I−η^-1/2 Δ), retaining the exact ΔYΔ term. Applying positive T⊗id and using ||T(I)||∞≤2, ||Δ||∞²≤C/M from section2 yields

  K²||(L⊗id)(Y)||∞ ≤ (1+η)K²||(T⊗id)(Y)||∞ + C(1+η^-1) L0/M.

This avoids an additive ambient Choi normalization error of size K²/√M. For K=k^n fixed local k, choose x=10 ln K (so conditional failure K²e^-x=K^-8), η=1/n. Combining with Gaussian bound, write L_j=K²||J(L_j∘...∘L_1)||∞, abusing L_j only in this recurrence as scalar (start L_0=K² for identity pure Bell Choi). Then on good events each step j to j+1 satisfies

  L_(j+1) ≤ 1+1/n + C_k[ sqrt(L_j n/M) + L_j n/M ],

with constant depending only on fixed k. Exact CPTP ensures reference marginal I/K for each Y so previous section re-applies. Conditional good probability at each layer ≥1−K^-8−C(1+M)e^-cK, uniform past; q fixed union bound tends1. All matrices still PSD and previous normalized Choi trace1.

Put b_n=n/M→0 exponentially. Using sqrt(z)≤1+z for z≥0, coarse recurrence L_(j+1)≤C_2(1+b_n L_j) for large n. Iterate q−1 steps (or none if q=1), getting L_(q−1)≤C_q[1+K² b_n^(q−1)], C_q fixed for fixed q and k, since finite geometric sum of C_2 b_n powers bounded. If q ln m>2 ln k, then K² b_n^q = n^q exp[n(2ln k−q ln m)]→0. Consequently b_n L_(q−1)→0. Applying the *sharp* noncoarse recurrence only at the final step gives L_q≤1+o(1), while L_q≥1 because Choi trace1.

Therefore normalized logical Choi J_q≤(1+ε_n) I/K² with deterministic ε_n→0 on high-probability event. By Choi positivity equivalence, (1+ε_n)R_τ−logical_composition is CP, and its trace scaling is ε_n since both maps TP. If ε_n>0 divide by ε_n to get CPTP Λ, then logical_composition−R_τ=ε_n(R_τ−Λ), so half diamond≤ε_n. If ε_n=0, equality follows by normalized Choi trace. This gives approximate CP order dominance, stronger than merely a Choi trace-distance or diamond-distance estimate, and completes strict upper. No assumption of independence of Kraus products across time (they are not independent); only fresh layer Gaussian Kraus and conditional previous Choi were used.

## 5. Prior comparison and scope caution
- Standard Haar-Stinespring/Ginibre normalization random-channel construction, e.g. Kukulski et al. *Generating random quantum channels*.
- Tropp, *User-friendly tail bounds for sums of random matrices* (arXiv:1004.4389), standard matrix Bernstein; Gaussian moment pairings and net bounds standard.
- arXiv:2409.06862 *Concentration of quantum channels with random Kraus operators via matrix Bernstein inequality* proves expansion and almost-randomizing bounds for specified random operator ensembles. A different possible route via random-expander traceless spectral norm O(sqrt(log K/M)) and diamond≤K times product norms may already imply the strict threshold at this exponent; do not claim novelty for expansion or constant-layer phenomenon absent full prior comparison. The proof above instead tracks normalized Choi max eigenvalue/CP dominance through exact Haar normalization.
- Recent Vattathode Prem–Di Candia–Bisio–Jäntti arXiv:2612.22373 Theorem 7 / Eq(50) and related discussion directly prove the two-independent-random-channel composition diamond upper in regime M≫K (our q=2 case), and their rank lower treats M≪K. This direct overlap is strong and must be credited. Our proof covers q≥3, including M<K, via one-layer conditional CP recurrence rather than relying on a full input net at K² dimension.
- Nechita–Puchała–Pawela–Życzkowski arXiv:1612.00401 random-channel diamond asymptotics and other random-matrix prior directly relevant. No claim to settle critical M^q=K² profile or novelty at q=1,2.

No local elementary-depth implementation claim, no arbitrary nonunital noise threshold beyond this family, no formal Lean replay, no historical priority or score increase. AI assisted in mathematical research and writing.
