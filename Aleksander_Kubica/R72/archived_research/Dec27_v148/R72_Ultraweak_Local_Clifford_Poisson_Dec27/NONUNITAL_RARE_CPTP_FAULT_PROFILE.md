# Nonunital rare CPTP faults: sharp entropy and Poisson/Gaussian complete profiles

Candidate extension to genuinely nonunital noise. Same even periodic 1D independent exact two-design/Haar native two-site gates. Let a FIXED single-qubit CPTP map M≠Id be applied at each site-time with independent probability p_n, identity otherwise, so physical local channel N_n=(1−p_n)Id+p_n M. M may be nonunital, including pure-state reset, amplitude damping of any fixed strength as a stochastic fault, etc. This does NOT cover general deterministic amplitude damping N_n with diminishing γ_n (extremal channels cannot generally be such fixed mixtures). Define
    θ=1−<Φ_2|J(M)|Φ_2>∈(0,1],    p_*=θ p_n,    a=ln(1/p_*).
All three profiles in FULL_HAAR_ENTROPY_POISSON_GAUSSIAN.md hold using this effective p_* for d_min and actual-restart distance d_restart=½||Φ−R_(Φ(τ))||diamond. Also d_τ has same limits. Specifically Poisson finite-error law (nonresonant α) at −ln p_*/n→α>0, nt p_*→λ; exact entropy cutoff ln4/(p_* ln1/p_*) when ln n≪a≪n; Gaussian profile under same stronger scale condition. The effective threshold equivalently ln4/S(J(N_n)) at leading multiplicative order. Native gates, superpolynomial/exponential depth only. No broad nonunital theorem.

## 1. Split a CPTP fault into scalar identity, traceless CP, and coherent cross terms

Choose Kraus K_i for M, write K_i=c_i I+L_i, c_i=Tr K_i/2, Tr L_i=0. Let F=Σ|c_i|²=<Φ_2|J(M)|Φ_2>, θ=1−F. TP implies Σ Tr K_i†K_i/2=1, hence Σ Tr L_i†L_i/2=θ. F=1 iff M=Id because normalized Choi rank1 Bell then. With fixed θ>0 define
    T(ρ)=θ^-1 Σ L_i ρ L_i†,   C=Σ overline(c_i) L_i.
Thus T CP (not assumed TP or unital), normalized Choi trace1 supported on traceless-vector space, and exact decomposition
    M=F Id+θ T+ (ρ→Cρ+ρ C†).
C traceless, finite fixed norm. Positive qubit operators T†I,T(I) have normalized trace1, hence each ≤2I. All remain true under embedding at any site in n qubits (tensor identity elsewhere); Choi support traceless globally since each L_i traceless.

In a fault-free bin interval let V_r prefix, V_m terminal ideal. Conditional one physical fault in the bin has averaged channel Ad_(V_m) composed with average over uniform site and row r of conjugated fault map Ad_(V_r†) M_site Ad_(V_r). Let bar T be corresponding average T, and bar C the average V_r† C_site V_r. It equals exactly Ad_(V_m) composed with
    F Id+θ bar T+ (ρ→bar Cρ+ρ bar C†).             (1)
Need to replace it by almost-unital CPTP active branch and control complete norm.

## 2. Concentration of one-copy traceless averages

For any fixed site and any traceless Hermitian matrix H on that site (embedded globally), norm≤K fixed, variables Y_r=V_r† H V_r have conditional mean0 given gates up to previous row. Indeed each full matching product of independent local exact 1-designs completely averages any global operator to normalized-trace scalar (pair twirls successively discard every site). For real s, bounded self-adjoint spectrum [-K,K] implies e^(sY)<=cosh(sK)I+sinh(sK)Y/K by scalar secant, so conditional mgf <=e^(s²K²/2)I. Golden–Thompson and iteration of trace exponential as in previous note give
    Pr[||(1/m)Σ Y_r||op>ε] <=2D exp[−m ε²/(2K²)]
(D=2^n), choosing s=±ε/K². The result is conditional on any independent prior bin history. Apply to real and imaginary Hermitian parts of C, and H=T†I−I and T(I)−I. Union over n sites and four choices (fixed K large enough). Averaging sites preserves norm. With tolerance ε_n=n^-3, after adjusting constants, per-bin failure ξ_n≤8nD exp[−c_M m ε_n²], and on success
    ||bar C||op<=2ε_n,    ||bar T†I−I||op<=ε_n,    ||bar T(I)−I||op<=ε_n.       (2)
Each matrix average defined by prefix conjugation of corresponding local operator; for effects this follows by adjoint and unital unitary duality. All bins of length m=t/n^4 superpolynomial here, so n^4 ξ_n→0. No independence between row variables asserted.

Define E=I−bar T†I/(1+ε_n) on success. Then 0<=E<=2ε_n I. Let CP map R_τ^E(ρ)=Tr(Eρ) τ, and
    hat T=bar T/(1+ε_n)+R_τ^E.
Hat T CPTP by effect identity, and CP difference bound
    ||hat T−bar T||diamond <= ε_n+2ε_n=3ε_n
using CP diamond norm equals max eigenvalue of adjoint identity. Also
    hat T(I)<= (1+2ε_n) I
by (2) and Tr(E)τ<=2ε_n I. Define hat T=R_τ on failure (still CPTP). On success (1) differs in diamond by at most 4ε_n+3θε_n≤7ε_n from Ad_(V_m) composed with F Id+θ hat T, since left/right multiplication channel difference cross norm≤2||bar C||op with arbitrary reference. Thus each one-fault averaged bin is approximated by CPTP mixture with *gate-independent* weights F,θ. This is the effective Bernoulli thinning mechanism; no deterministic Kraus-event probability inferred from state-dependent Kraus T.

## 3. Active-branch Choi maximum-eigenvalue recursion

For any initial normalized Choi density J with reference marginal τ independent of current bin, ||J||op<=R, the same conditional mixing as FULL_HAAR_ENTROPY_POISSON_GAUSSIAN.md applies to conjugated T in fresh L_n=O(n²) gate stretches. Indeed J(T_site) PSD trace1 supported in traceless sector, HS norm<=1, so BHH two-copy gap implies op deviation from Haar mean Π0/(q−1)≤q^-2. Mean CP order <=(1+δ)R_0 with δ<=q^-1, same as prior. Therefore X_r=[(Ad_(V_r†) T_site Ad_(V_r)) tensor id](J) has mean conditionally <=μ0 I_q on L-spaced rows, μ0=(1+δ)/(q−1), and is PSD with norm<=2R because T_site(I)<=2I.

Apply the one-sided Golden–Thompson matrix concentration and residue/site union from previous note, now replace R by 2R in the secant/mgf bound. With probability at least 1−ζ_n, ζ_n=n L_n q e^(-4n²), obtain
    ||(bar T tensor id)(J)||op <= A_n/q+fR,
where A_n=1+O(1/n), f=O(n^5/m). Discarded first residues' samples cost <=2L_n R/m included. This is uniform conditional on earlier chosen bins and their J; current bin gates independent. No need T TP for Chernoff: positivity and operator bounds suffice.

On (2) success, trace-fixing correction applied to J satisfies
    (R_τ^E tensor id)(J)=τ tensor Tr_B[(E tensor I)J] <=2ε_n τ tensor τ
(the effect trace identity on J can equivalently write square-root E insertion, preserving positivity and order). Thus
    ||(hat T tensor id)(J)||op <= (A_n+2ε_n)/q+fR.
Hat T CPTP preserves reference marginal, and terminal unitary norm invariance. Total probability of failed estimate <=ξ_n+ζ_n. If r active bins are separated by arbitrary idle unitary bins, iterate deterministic caps with R_initial=1 as previously:
    ||J_active||op <= f^r + (A_n+2ε_n)/(q(1−f))
except failure <=r(ξ_n+ζ_n). Hence the active branch CPTP channel has half diamond to R_τ at most
    min(1, q f^r+ max(0,(A_n+2ε_n)/(1−f)−1))
on success by CP upper Choi order. This contraction depends on number r of active bins, not original fault count.

## 4. Original fault count, bin conditioning, effective active count

Original count K∼Bin(nt,p_n). All regimes have K<=n with probability→1 (mean finite or O(n/a) since θ fixed >0). Divide into n^4 equal bins length m=floor(t/n^4), remainder <n^4. Given K=k<=n, probability two original fault locations in same bin or any in remainder <=2 k²/n^4+k n^4/t=o(1) uniformly as prior note. Given distinct bins and indices, fault locations independent uniform within bins. Physical averaged conditional channel is product of one-fault averaged bin channels interspersed with ideal unitary stretches. Let gate-good event all full bins satisfy (2), probability≥1−n^4 ξ_n→1. For good bin patterns k<=n, replace all one-fault averages by (1)'s CPTP approximations: physical conditional channel diamond difference ≤7 k ε_n=o(1) by telescope of CPTP channels. This is pointwise over gate-good event. Patterns with collisions, remainder, or K>n have total deterministic weight o(1), so can ignore at cost o(1) in half diamond/trace. For independence in upper, use conditional cap estimates (3) without conditioning globally on gate-good; failure probabilities explicitly included.

Expand each replacement mixture F Id +θ hat T using independent Bernoulli active indicators of probability θ for each original bin; all inactive bins are exactly ideal unitary evolution. Let R denote effective active count. In full abstract original fault-count/indicator distribution (before discarding bad patterns), R∼Bin(nt,θ p_n) exactly by independent binomial thinning. Dropping bad patterns changes any R-event probability by o(1). For fixed original pattern and active subset independent of gate choices, Choi norm recursion from Section3 applies with r=R, conditional on preceding gates. Average upper across patterns by convexity, pay uniform tiny failure and discarded mass. Thus for any light-range r where ln(q f^r)→−∞ uniformly, its conditional channels contribute o(1) expected half diamond to R_τ; heavy/other counts cost at most their mass. Same light threshold as prior, since ln f<=−ln t+O(ln n), t scale described using p_* and θ fixed. Markov yields in-probability upper.

## 5. Heavy-rank lower and actual restart

For lower on gate-good event, consider replacement CPTP surrogate mixture over original good bin patterns k<=n and active subsets r<=r_h. For each active bin use ONLY CP component bar T/(1+ε_n) of hat T, omitting τ-replacer correction. This defines a positive subnormalized Choi contribution H_h dominated by surrogate heavy branch. Omitting correction loses trace at most 2 r ε_n by trace telescope: each component T' trace-nonincreasing with adjoint identity >=(1−2ε_n)I; any input state retains trace >=1−2ε_n. This holds for arbitrary system/reference input (positive). Hence
    Tr H_h >= Pr[R<=r_h] −o(1)
uniformly gates on good event, with losses from discarded original patterns and r<=n. Surrogate mixture can be completed to channel by keeping original physical conditional channels for discarded patterns; actual channel differs by o(1) diamond on gate-good event.

H_h supported on span of all Choi fault paths with at most r_h ACTIVE sites, where at each active site linear Kraus L_i traceless and span dimension<=3. Inactive sites contribute identity, all ideal gates included as before. The scalar factor 1/(1+ε_n) per active bin affects weights, not support. For each r active distinct site-time locations, path product is multilinear in the local L_i, so space of possible path vectors spanned by <=3^r vectors for that location list, even if Kraus representation longer or nonunitary. Thus rank of heavy support Q<=Σ_{r<=r_h}3^r binom(nt,r) <= (r_h+1)(3nt)^r_h. This bound is independent of ignored inactive original fault positions and of bin-pattern averaging, because all inactive evolution ideal. H_h positive supported there. Surrogate Choi accepts Q with mass≥Tr H_h; actual J accepts Q with mass≥Pr[R<=r_h]−o(1) by diamond closeness.

Also actual output Φ(τ) is o(1) half trace from τ on gate-good event. Each replacement one-fault bin map sends I to <=(1+2ε_n)I (hat T bound, convex with identity, unitary preserves), so good conditional paths output from τ at most (1+2ε_n)^n τ, implying half trace to τ at most (1+2ε_n)^n−1=o(1) by positive part of density difference. Convex mixture with discarded mass o(1) and actual-surrogate channel approximation preserves o(1). Thus actual output marginal of J is τ+o(1) in trace norm, not assumed exactly unital.

For any comparator ω, spectral projection P onto ω eigenvalues<=g/D, g>1, has complement rank<=D/g, hence actual J tail on (I−P)⊗I <=1/g+o(1) using actual marginal closeness. Test effect (P⊗I) Q (P⊗I) as before gives min comparator half diamond >=Pr[R<=r_h]−o(1)−2sqrt(1/g+o(1))−g rank(Q)/q. Whenever rank(Q)/q→0 choose g→∞ slowly with last term→0. Uniform all comparators lower. Since actual restart comparator Φ(τ) is o(1) from τ in half trace, its distance differs from d_τ by o(1), and itself ≥d_min. This proves the same profile for all three distances.

## 6. Profiles and entropy convention

The light-upper and heavy-rank log bounds depend only on r, ln t=a+O(ln n) in subexp, ln(nt)=a+O(ln n), f=O(n^9/t), and actual active count R∼Bin(nt,p_*). Thus exactly the asymptotic argument of FULL_HAAR_ENTROPY_POISSON_GAUSSIAN.md Section5: nonresonant Poisson exp regime, resonance sandwich, subexp entropy threshold, and Gaussian window under a≫n^(1/3)(ln n)^(2/3). All bounds on bad patterns and gate concentration vanish uniformly because p_* superpoly small and θ fixed >0. Leading entropy S(J(N_n))=p_* [ln(1/p_*)+O_M(1)]: in basis |I> plus traceless sector, normalized Choi has block [[1−θ p, p b†],[p b,p C0]] with C0 PSD trace θ. Largest eigenvalue λ≥1−θ p, separated from spec(p C0)=O(p); Schur complement shows λ=1−θ p+O(p²) since b fixed. Therefore total of other eigenvalues w=1−λ=θ p+O(p²), entropy =h(w)+w H(normalized remaining at most3 eigenvalues)=p_* (ln1/p_*+O_M(1)). Hence exact leading multiplicative threshold ln4/S(J(N_n)).

## 7. Scope and prior

This genuinely includes stochastic nonunital fixed faults, not merely Pauli/unital channels: e.g. M pure-reset has F=1/4, θ=3/4, so effective rare event probability is 3p/4. M can be any fixed qubit CPTP ≠Id. The constituent BHH two-design gap, Kraus decomposition, CP order, Golden Thompson and concentration methods are standard. Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured-white-noise results focus incoherent weak noise, principally unital; Mele Hexagon v2 full diamond fixed-noise/weak upper relevant but different regime and rate. Prior historical review still required; no claim of ordinary deterministic weak AD, polynomially weak p, or unrestricted nonunital N_n. No formal verification or external review yet. AI-assisted mathematical research.
