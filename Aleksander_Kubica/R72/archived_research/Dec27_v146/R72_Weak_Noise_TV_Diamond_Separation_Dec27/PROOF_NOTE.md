# R72: weak-noise complete retention despite logarithmic measured-output forgetting

2026-12-27. Written elementary entropy/rank lower bound and AD trajectory refinement; no historical priority claim. Direct operational separation at the amplitude-damping regime explicitly highlighted in Go–Jeong–Oh–Lim arXiv:2612.34989v1.

## 1. General environment entropy budget, arbitrary gates and inputs

Let N qudits each dimension d, D=d^N, and arbitrary depth-t unitary circuit (global or local, gates fixed or random). After each layer apply fixed single-site noise channel N_chan at every site (can vary with N). Fix Stinespring isometry V for N_chan with complementary map N^c; define
    H_env=max_ρ S(N^c(ρ)),
maximum over all one-site density operators, natural logarithms. Environment entropy invariant under choice of minimal complement, or extra pure ancillary factors. Repeated uses employ fresh environments. The circuit channel is Φ. Let J=(Φ⊗id)(|Ω_D><Ω_D|) normalized Bell Choi on output B and full input reference R. Global circuit Stinespring acting on half Bell gives pure B R E. Therefore
    S(J)=S(E) ≤Σ_(all Nt env registers e) S(E_e) ≤ N t H_env.
The last inequality holds even with reference/previous noise correlations: each env marginal equals complementary output on corresponding local site marginal before that use, and later TP dynamics elsewhere do not change it. Subadditivity bounds total environment entropy without assuming any independence.

For arbitrary α∈(0,ln d), spectral projector Q=1_{J≥e^(−αN)} has rank≤e^(αN) since Tr J=1. Excluded spectral mass≤S(J)/(αN): each omitted positive eigenvalue λ has −ln λ>αN, and sum −λ lnλ accounts. Hence Tr QJ≥1−t H_env/α. On any replacer comparator ω (may be arbitrarily correlated across sites and chosen after knowing circuit), normalized Bell Choi is ω⊗I_R/D and op norm≤1/D. Thus
    Tr Q(ω⊗I/D)≤e^(−N(ln d−α)).
Single Bell probe and effect Q prove uniform exact lower
    inf_ω ½||Φ−R_ω||diamond ≥ 1−t H_env/α−e^(−N(ln d−α)).
Cap by zero if negative. In particular t_N H_env,N→0 forces min full reference diamond→1 for EVERY deterministic gate realization, not merely in probability. If Δ≤ε<1 fixed, necessary t H_env≥α(1−ε−e^−...) for any fixed α<ln d. Let α approach ln d to obtain asymptotic necessary entropy budget ≥(1−ε)ln d per site. This is a lower bound, not sufficiency or optimal threshold.

## 2. Amplitude damping exact weak-noise comparison

For qubits amplitude damping strength γ∈[0,1], Kraus K0=|0><0|+sqrt(1−γ)|1><1|, K1=sqrtγ |0><1|, use two-dimensional environment basis marking Kraus outcomes. Complementary output has diagonal jump probability p=γ ρ_11≤γ. Entropy ≤binary Shannon h(p) because dephasing cannot decrease von Neumann entropy (unitary averaging by Z and concavity). For γ≤1/2, h(p)≤h(γ); attained by input |1>, whose complement diagonal. Thus H_env=h(γ). Lower becomes
    Δ≥1−t h(γ)/α−e^(−N(ln2−α)).
For γ→0, h(γ)=γ ln(1/γ)+O(γ), hence t=o(1/[γ ln(1/γ)]) guarantees Δ→1 uniformly all arbitrary gates. Conversely constant desired complete error ε requires t=Ω(1/[γ ln(1/γ)]) in this weak-noise asymptotic.

At γ_N=c sqrt((ln N)/N) for fixed c>0, t=O(ln N), t h(γ_N)=O((ln N)^(5/2)/sqrt N)→0. For ANY dense local Haar circuit or any chosen gates under this noise, every logarithmic-length suffix regarded as a channel remains at distance 1−o(1) from EVERY replacer in full-reference diamond. Yet Go et al arXiv:2612.34989v1 Corollary2 explicitly applies at this γ_N to measured output forgetting of the prefix from any fixed circuit-independent input under its stated depth conditions: bias b=γ, dissipation ν=(4γ−γ²)/3, so N b²=c² ln N, and ndν≥C ln(2/ε) for logarithmically large d and fixed ε. Their theorem replaces prefix before cut by maximally mixed state and retains ℓ=ceil(L ln(N/ε)) sufficiently large logarithmic suffix, with mean measured TV ≤ε/2. Their Thm1 bounds measured TV² for fixed circuit-independent probes via noiseless collision moments and noise comparison factor. There is no diamond claim in their work and no contradiction: their actual cut state comes from prior circuit evolution and measured classical output criterion, while our complete channel probe is maximally entangled and output/reference joint effect Q can depend on gates. This shows precisely why their measured suffix result does not extend to full-reference channel forgetting on the same weak-noise scale.

## 3. Stronger AD trajectory support converse (under growing jump budget)

The previous entropy Markov test at t h(γ) nonzero gives a constant-error lower, not full sharp converse. For AD exploit bounded conditional jump count.

Order all L=N t local noise uses chronologically, commuting same-layer site uses can be any order. On Bell input, realize Kraus trajectory via measuring each fresh environment in jump/no-jump basis. Condition on past outcomes and corresponding normalized state (with reference), next jump probability p≤γ because K1†K1=γ|1><1| regardless of entanglement or intervening gates. Let Jcount total jumps. For s>0 conditional step moment ≤1−γ+γ e^s, so induction yields E e^{s Jcount}≤(1−γ+γ e^s)^L. Therefore for fixed δ>0 and q=(1+δ)γ<1,
    Pr(Jcount>L q) ≤ exp[−L D_bin(q||γ)]
by optimizing Chernoff. For γ≤γ0<1/(1+δ), D_bin((1+δ)γ||γ)≥c_δ γ for sufficiently small γ, from Taylor limit [D/γ]→(1+δ)ln(1+δ)−δ>0; on closed residual positive interval bounded below by continuity. Or standard Chernoff bound exp[−Lγ((1+δ)ln(1+δ)−δ)] follows directly using (1−γ+γ e^s)^L≤exp[Lγ(e^s−1)] at s=ln(1+δ). Thus for Lγ→∞, tail o(1).

Bell Choi is sum of rank-one vectors from all Kraus trajectories, weighted by their squared norm probabilities. Projector P onto span of trajectories with Jcount≤Lq has true acceptance≥1−tail, rank≤Σ_{k≤Lq} binom Lk≤exp(L h(q)) for q≤1/2 (standard binomial type bound, derive by expanding (q+1−q)^L and bounding Bernoulli weight of each such string below e^-Lh(q), since q≤1/2 and k≤Lq). Thus any comparator ω⊗I/D acceptance≤exp[L h(q)−N ln2]. If
    limsup_N t h(γ) < ln2,   γ≤1/2,   Lγ=N t γ→∞,
choose small fixed δ>0 such that (1+δ) limsup t h(γ)<ln2 and q≤1/2 eventually (this last condition automatic if γ→0; explicitly impose it if γ doesn't vanish). By concavity h(0)=0, h((1+δ)γ)≤(1+δ) h(γ). Then t h(q)≤ln2−constant, so false acceptance exponentially small and true→1. Gives a strong converse Δ→1 uniformly gates throughout strict entropy-budget side for weak AD with growing total jump budget. Exact statement requires q≤1/2; if γ_N→0 this holds as needed. For t h→0, simpler entropy proof already covers even nongrowing jump budget.

No assumption that Kraus vectors independent or orthogonal. Reference can be arbitrary, comparator optimized; our fixed Bell probe suffices. Does not prove achievability at entropy threshold, which may depend architecture and noise.

## 4. Scope and prior

These are elementary entropy exchange / smooth trajectory rank converses, not inventions of Stinespring entropy inequalities or typical subspaces. They explicitly identify a robust operational separation at the actual weak-noise example in Go et al, valid for every gate sequence and minimum over all replacers. For fixed nonunitary noise independent of N they impose only constant depth lower; native-local fixed-noise logarithmic lower from separate disjoint-cone theorem is stronger in that regime. No historical priority, no upper, no Lean verification, no claim of contradicting measured-TV literature. AI-assisted research and writing.
