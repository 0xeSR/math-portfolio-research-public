# Stronger non-EB qubit depth-two forgetting via jump-conditioned support compression
Private R72 continuation, 27 December 2026. This strengthens `GLOBAL_HAAR_NON_EB_QUBIT_AD.md` by compressing each first amplitude-damping Kraus branch into a smaller support determined by its observed mathematical jump set, without physically observing jumps or adapting the Haar gate. Full complete-diamond conclusion, global scrambling macro-depth only; no optimal damping boundary or priority claim.

## Theorem
For survival s∈(0,1) define r_s∈(0,1) uniquely by

    1−r_s = r_s^s,
    R(s)=−ln(1−r_s).

Let h denote binary entropy in natural logs. If

    h((1−s)/2)−h(s/2) > R(s),

then n-qubit non-EB channel AD_s^⊗n, followed by independent global Haar U and another AD_s^⊗n (with arbitrary initial global preunitary V), converges in quenched complete half-diamond to the product output replacer σ_s^⊗n, σ_s=diag(1−s/2,s/2), with exponentially small error except superexponentially small Haar exceptional probability. One-layer min-replacer distance→1 for every V, so exact global macro-depth2. This criterion includes s=1/5 by exact proof below, improving the earlier sufficient h(s) rate and explicit s=1/8 example. No claim that criterion necessary.

## 1. Uniform jump-conditioned branch truncation
First damping has single-site Kraus K_0=diag(1,√s), K_1=√(1−s)|0><1|. For each J⊂{1,...,n}, tensor Kraus K_J with K_1 on J and K_0 elsewhere. If an input computational label has excitation set S and |S|=w, only branches J⊂S are nonzero; in branch J of size j, output basis excitation set S\J has size m=w−j and all sites in J are ground. Branch probability is (1−s)^j s^(w−j); summing across J gives j∼Binomial(w,1−s). No physical measurement of J is proposed—this is a fixed Kraus decomposition used to bound the channel.

Choose fixed δ>0 and define projection P_J onto the subspace V_J spanned by output labels with sites in J all ground and surviving excitation count m satisfying

    |m−s j/(1−s)|≤δ n.

This is a two-sided band, essential for compressing branches near total initial excitation. For a basis input of weight w, omitted probability summed over J is

   Pr[|w−j/(1−s)|>δ n]
   =Pr[|j−(1−s)w|>δ(1−s)n]
   ≤ 2 exp(−2 δ² (1−s)² n)

by Hoeffding, using w≤n (w=0 has zero omitted mass). Each K_J†(I−P_J)K_J is diagonal in computational basis because K_J maps basis states either to zero or distinct surviving labels, and P_J is diagonal. Thus summed missing effect is diagonal and bounded by ε_n I for ε_n as displayed, uniformly over coherent or entangled input. The sum of subnormalized branch traces is1 by TP.

For arbitrary input with passive reference (and arbitrary preunitary), let ω_J=(K_J⊗I)ρ(K_J†⊗I). Put ω'_J=(P_J⊗I)ω_J(P_J⊗I). By gentle measurement scaled to subnormalized positive states,

    ||Σ ω_J−Σ ω'_J||_1
       ≤ Σ_J 2√[Tr ω_J · Tr((I−P_J)ω_J)]
       ≤2√ε_n

by Cauchy and uniform missing effect. No assumptions on branch orthogonality, reference dimension, or observer access to J. Each retained branch lies in a fixed support V_J independent of input and Haar gate; there are at most 2^n such supports.

## 2. Exact support exponent R(s)
For fixed J of size j, δ-band support rank is Σ ⁠binom(n−j,m) over allowed integers m. Write q=j/n,x=m/n. On compact triangle q,x≥0,q+x≤1 define F(q,x)=(1−q) h(x/(1−q)) for q<1, with F(1,0)=0; continuity at this corner follows 0≤F≤(1−q)ln2. Standard entropy bound binom(N,m)≤exp[N h(m/N)] (since probability of that term under Bernoulli m/N≤1), including edge m=0,N by continuity. Hence rank≤(n+1) exp[n sup F(q,x)] over |⁠x−s q/(1−s)|≤δ and triangle. As δ↓0, sup over these nested compact sets tends to max along exact line x=s q/(1−s); compactness and continuity give by a convergent maximizing subsequence. Parametrize line by w∈[0,1] as q=(1−s)w, x=s w. Exact max is

    max_{w∈[0,1]} [1−(1−s)w] h( s w / [1−(1−s)w]).

Set r=s w/[1−(1−s)w] ranging [0,1]; invert w=r/[s+(1−s)r], and 1−(1−s)w=s/[s+(1−s)r]. Thus objective G(r)=s h(r)/[s+(1−s)r]. Its derivative sign on (0,1) is that of

    s h'(r)+(1−s)(r h'(r)−h(r)) = ln(1−r)−s ln r,

since r h'(r)−h(r)=ln(1−r). This decreases strictly from +∞ to−∞, so unique stationary maximum r_s solves 1−r_s=r_s^s. At that point G(r_s)=s h'(r_s)/(1−s)=−s ln r_s=−ln(1−r_s)=R(s). Both endpoints give 0. Therefore for any fixed margin ζ>0 there exists δ>0 small enough that, for all sufficiently large n, every V_J has rank≤exp[n(R(s)+ζ)] (absorb n+1 into slight margin). Branches with empty band are zero and harmless.

In particular this exponent is strictly less than ln2 for s<1 because r_s<1/2 (evaluate derivative sign at 1/2). The entropy condition in theorem gives strict slack over R(s), as needed below.

## 3. Uniform support-family theorem applies
For second AD_s, normalized Choi entropy h((1−s)/2) and actual tracial-input output entropy h(s/2) were derived in earlier AD note by orthogonal Kraus vectors. Choose ζ>0 small so R(s)+ζ < min(ln2, h((1−s)/2)−h(s/2)). Then choose δ giving support rank rate R(s)+ζ as above. Apply the sharp rank-sensitive global Haar theorem in `GLOBAL_HAAR_KRAUS_RANK_SHARP_ENTROPY.md` to this fixed family V_J of at most2^n subspaces and K_n≤exp[n(R(s)+ζ)]. Its proof only uses exponential bound on number of supports, their dimensions and entropy slack, so no need for exact Kraus rank constraint. All estimates remain valid with K=that upper and L=2; choose Haar concentration η=e^(−α n), α<½(ln2−R(s)−ζ). Thus, on a high-probability good Haar event, the second centered channel Ξ=AD_s^⊗n∘Ad_U−R_{σ_s^⊗n} has half trace error≤b_n (exponentially small) on every normalized input/reference state supported in any V_J, all at once. Apply branchwise to ω'_J with trace scaling and sum triangles; total retained trace≤1. For the omitted disturbance Σω_J−Σω'_J, centered complete trace norm≤2 times its trace norm, hence half error≤2√ε_n. Total half error≤b_n+2√ε_n on every original input and preunitary and reference. This proves full diamond; actual restart comparison factor2. One-layer lower and non-EB Choi partial-transpose proof from sibling AD theorem apply unchanged for s>0.

## 4. Exact s=1/5 witness
At s=1/5, test r=1/4: (1−r)^5=(3/4)^5=243/1024<1/4. Thus ln(1−r)−(1/5)ln r<0, and strictly decreasing derivative sign implies r_s<1/4. Consequently R(s)<ln(4/3).

Second-channel entropy slack is h(2/5)−h(1/10)=(6 ln3−7 ln2)/5 by direct exact entropy expansion. It exceeds ln(4/3)=2ln2−ln3 because 11ln3−17ln2>0, equivalently 3^11=177147>131072=2^17. Thus entropy inequality is strict at s=1/5 (and an open neighborhood by continuity), proving exact global macro-depth2 for a damping channel with20% survival rather than the earlier12.5% explicit witness. This is still not weak damping or all s.

## Scope
Jump labels are mathematical Kraus branches only; no decoding of observed environment or input-dependent choice of Haar gate. Uniform summed missing effect and trace-norm disturbance ensure reference-complete validity. Standard amplitude-damping binomial Kraus law, conditional entropy, gentle measurement and Haar decoupling credited; candidate new deduction is the exact optimized branch support exponent coupled to previous uniform rank-sensitive theorem. Historical priority unconfirmed. The broader arbitrary local gates/nonunital circuit problem remains open. No Lean verification/public disclosure/rating claim.
