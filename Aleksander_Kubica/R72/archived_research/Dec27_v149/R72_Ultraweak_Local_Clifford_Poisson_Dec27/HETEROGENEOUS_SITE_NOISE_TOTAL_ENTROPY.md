# Heterogeneous local noise: only total normalized-Choi entropy controls the ultraweak cutoff

This extends ALL_QUBIT_CPTP_ULTRAWEAK_PROFILE.md, FIXED_QUDIT_DIMENSION_EXTENSION.md and ARBITRARY_CONNECTED_GRAPH_COVERAGE_EXTENSION.md. Fixed local dimension d>=2, n sites on any connected interaction graph, independent local exact unitary 2-design gates in a matching schedule covering every edge within b_n=poly(n) consecutive layers, independent sitewise noise after every layer (also idle sites). Allow a DIFFERENT arbitrary CPTP map N_{i,n} at each site i, fixed across physical time. No uniformity in their nonunitality, orientation, Choi rank or individual rates. Some or all but one sites may have exact unitary noise.

Let J_i be normalized Choi states, p_i=1−λ_max(J_i), P_n=Σ_i p_i>0, a_n=ln(1/P_n), E_n=Σ_i S(J_i). Assume total noise in the ultraweak regimes below. Then all three distances d_min, d_restart and d_τ have the same new profiles, and Φ_t(τ)->τ in half trace in probability:

* If a_n/n→α∈(0,∞] and t P_n→λ∈(0,∞), nonresonant α (2ln d/α not a positive integer), limit Pr[Pois(λ)<2ln d/α] for finite α. At α=∞ the intended limit e^-λ (only zero faults heavy). At resonance k0 α=2ln d, lower Pr[Pois(λ)<k0], upper Pr[Pois(λ)<=k0].
* If ln n=o(a_n), a_n=o(n), and t P_n a_n/n→c∈(0,∞), c≠2ln d, limit1 below 2ln d and 0 above. The exact multiplicative threshold is
      t*=2n ln d / E_n.
* Under same subexp regime and a_n≫n^(1/3)(ln n)^(2/3), K_*=2n ln d/a_n, if t P_n=K_*+x√K_*+o(√K_*), limit Φ_G(−x).

Thus even all ultraweak noise concentrated on a single physical site has the same asymptotic entropy-volume threshold (for fixed total E_n) as noise spread across all sites, provided random interaction graph mixing coverage holds. Superpolynomial depth offsets spatial transport; no such assertion at ordinary fixed/poly-small noise. This is a native-local but ultraweak theorem, not unrestricted deterministic circuits.

## 1. Sitewise dominant-Kraus amplification and rotating carriers

For each p_i>0 use the canonical dominant Kraus polar argument of ALL_QUBIT_CPTP_ULTRAWEAK_PROFILE: orientation V_i, Q_i positive with Tr Q_i/d=p_i and ||Q_i||<=d p_i, canonical jumps orthogonal to sqrt(I−Q_i). Since max_i p_i<=P_n is superpoly small, take common δ=n^-3, A_i=δ/p_i>=1. Amplified CPTP fault M_i has effective active weight θ_i=δ+O_d(δ²) uniformly, and N_i'=Ad_(V_i†)N_i has diamond difference O_d(δ p_i) from Ntilde_i=(1−r_i)Id+r_i M_i where r_i=1/A_i=p_i/δ. For p_i=0 normalized Choi rank1 and TP imply single unitary Kraus; take carrier V_i that unitary and N_i'=Id, r_i=0. There is no fault on that site.

With idle sites use rotating frame W_j=tensor_i V_i^j as in graph extension. Physical layer gates conjugated by W_(j-1) remain local on exact same matching, independent exact designs. Noise in this frame is deterministic site/time conjugation of N_i' (and M_i), preserving θ_i, p_i and all uniform norm bounds. Final carrier preserves τ and bijects comparators.

Total telescope error in diamond between original and approximated physical circuit is <=C_d δ t Σ_i p_i=C_d δ t P_n=o(1): tP_n finite or O(n/a_n) in all regimes. Effective probability per site is e_i=r_i θ_i=p_i(1+O_d(δ)), hence Eprob=Σ_i e_i=P_n(1+O_d(δ)), and log(1/Eprob)=a_n+O_d(δ). (Eprob is probability sum, not entropy E_n.)

## 2. Heterogeneous rare-fault binning remains exact

Each physical approximant location (i,j) independently has original fault with probability r_i, constant in j (0 allowed). Original counts per site K_i∼Bin(t,r_i) independent; K=Σ K_i expectation t P_n/δ=O(n^4), so Pr[K>n^5]→0. Given entire vector (k_i), the k_i distinct fault times at each site are uniform k_i-subsets of {1,...,t}, independently across sites. Use B=n^12 bins of m=floor(t/B) rows and trailing <B rows. Conditional any counts total k<=n^5:
- each fault's marginal time uniform, so trailing failure <=k B/t;
- for two events at different sites their times independent uniform, same full-bin probability <=m/t<=1/B; for two events at same site their distinct uniform times have same-bin probability <=m/(t−1)<=2/B for large t. Thus union collision <=2k²/B. (Uniform random labeling/order of per-site chosen time subsets may be used to define the individual pair events.)
Consequently deterministic overall bad pattern mass o(1), uniform site-rate vector and conditional counts.

Conditional distinct full-bin event and on the selected bin indices AND assignment of one site to each selected bin, the actual fault times are independent uniform within their assigned bin. This follows directly from the product of uniform per-site time-subset probabilities: all time choices in disjoint assigned bins have equal weights, and exactly product support of m choices per bin. No conditional independence of site assignments needed. This replaces earlier homogeneous-location assumption. Original fault counts and bin/site pattern choices independent of circuit gates.

## 3. One-fault averages and active branches uniformly over sites/time

For each possible bin and site, define its one-original-fault averaged CPTP channel, averaging only uniform row (site fixed). Its M_{i,j} fault map may be deterministic rotating-frame conjugation varying by row, but identity scalar F_i=1−θ_i constant for that site. Split into F_i Id+θ_i T_{i,j}+cross(C_{i,j}), normalized Choi of T PSD trace1 on traceless sector, T†I,T(I)<=dI, cross C<=sqrt(d). All these bounds uniform regardless p_i,θ_i. Fresh coverage first-moment stretches make traceless deterministic row-specific matrix averages conditionally mean zero; fresh polynomial two-moment stretches give same CP mean (1+δ')R0 with δ'<=q^-1 for each T_{i,j}. Thus one-copy concentration tolerance ε=n^-7, trace-fixing hat T and active Choi op recursion from preceding notes work for every fixed site/bin without changes. Use union over n possible sites and B bins for one-copy good event; polynomial count harmless. Two-copy conditional norm failure estimates uniform site/timing, average over independent patterns. No need average over sites within a bin to obtain contraction.

Replace each k<=n^5 good-pattern one-fault average by unitary composed with F_i Id+θ_i hat T_i, diamond loss <=7kε=o(1), active indicator weights Bernoulli θ_i per original site fault independent across locations. Under full abstract original-fault/active-thinning model, effective active count
      R = Σ_{i=1}^n Bin(t,e_i)
(sum independent bins in its distribution; these binomial count variables not the time partitions), exactly Poisson-binomial with mean μ=t Eprob. Discarding original bad patterns changes any R-event probability o(1). Fixed chosen active-site/time-bin pattern has r active channels, interspersed ideal unitaries, so cap recursion ||J||op <= f^r+(1+O(1/n))/(q(1−f)) except tiny probability. Here f<=poly(n)/t with exponent depending graph coverage. Whenever ln(q f^r)→−∞ uniformly in light range, complete diamond→0 in expected conditional contribution by CP upper domination. This is unchanged from homogeneous proof.

Heavy support also unchanged: omit small trace correction from hat T in active branches producing positive subnormalized mass ≥Pr[R<=r_h]−o(1) supported on span of at most r_h active-location path vectors, each local traceless Kraus span dim d²−1. Rank <=(r_h+1)[(d²−1)nt]^r_h; original inactive site faults act ideally and hence add no support count. Approximate full output τ+o(1) because each good bin map sends I<= (1+2ε)I, and kε=o(1). Actual Choi accepts heavy support with stated mass despite approximation. Comparator spectral low-eigenvalue trimming with approximate output τ gives uniform lower whenever rank/q→0. Thus all relevant upper/lower entropy exponents depend on r ln t or r ln(nt) plus O_d(r ln n), not the distribution of which sites fault.

## 4. Total entropy and count limits

Write P=P_n, a=ln1/P. Since individual p_i<=P, each normalized Choi entropy
    S(J_i)=p_i ln(1/p_i)+O_d(p_i)
(uniform, with p_i=0 contribution0). Let w_i=p_i/P. Sum:
    E_n=P[a+H(w)+O_d(1)] = P[a+O_d(ln n)].
Thus E_n/(P a)→1 whenever a≫ln n, independent noise concentration. In subexp scaling t P a/n→c we have ln t=a+O(ln n), ln(nt)=a+O(ln n). Also μ=t Eprob=tP(1+Oδ). Since independent effective Bernoulli indicators have variance Σ te_i(1−e_i) between μ(1−max e_i) and μ, same concentration K/μ→1 if μ→∞, and Lindeberg CLT if centered scaled by sqrt μ (bounded summands, max e_i→0). For finite μ→λ, Poisson limit via product generating function: log E[z^R]=Σ_i t ln(1+e_i(z−1))=(z−1)μ+O(t Σ e_i²) and tΣe_i²<=μ max e_i→0 (fixed z in [0,1]); uniqueness gives Pois(λ).

Exponential finite α: ln t/n→α, fixed k heavy if kα<2ln d, light if kα>2ln d, exactly Poisson profile/sandwich by support/conditional upper and bounded tail. α=∞ fixed k>=1 all light, k=0 heavy, giving e^-λ. Subexp: μ~c n/a, heavy union threshold k_h<(2ln d)n/a via rank exponent, light upper k>(2ln d)n/a via q f^k exponent, same strict cutoff. Gaussian: overhead K_* ln n=o(a sqrt K_*) as before, and μ−tP=O(δ n/a)=o(1), so same heavy/light CLT sandwich with δ'√K* margins, δ'→0. All three profiles carry to original channel by deterministic o(1) diamond and restart-state near τ.

The scope is arbitrary sitewise fixed-in-time CPTP noise with total impurity superpoly small, arbitrary connected interaction graph with polynomial coverage, fixed d and independent exact local designs. No assumption equal rate, no need nonzero noise every site, no claim correlated faults or time-varying probabilities beyond deterministic rotations. No priority assertion; same BHH and primary measured-white-noise comparisons as earlier notes. AI-assisted mathematical research.
