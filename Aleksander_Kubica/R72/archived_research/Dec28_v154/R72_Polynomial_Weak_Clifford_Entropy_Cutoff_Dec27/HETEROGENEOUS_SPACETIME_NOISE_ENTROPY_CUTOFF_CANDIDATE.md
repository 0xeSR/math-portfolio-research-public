# Heterogeneous space-time local noise and cumulative entropy threshold

December 28. Candidate extension of the arbitrary idle-site, constant-edge-coverage result in R72_IDLE_SITE_DENSE_MATCHING_ENTROPY_CUTOFF_DEC28.md and R72_IDLE_SITE_NO_DENSITY_REFINEMENT_DEC28.md. Removes homogeneous local noise and uniform positive lower impurity. Allows deterministic local CPTP maps varying arbitrarily by site and layer, some exactly unitary, provided the per-layer average impurity stays comparable to a global upper scale. The exact threshold is then cumulative normalized local Choi entropy.

## Theorem candidate

Fix d,b. For each n take a connected graph with deterministic partial matching layers, every edge appearing in every b consecutive layers; all idle sites permitted. Every active pair gate is independent exact local 2-design, arbitrary laws. After layer j, site v receives arbitrary deterministic local CPTP channel N_{v,j}, normalized Choi J_{v,j}, impurity p_{v,j}=1−λ_max J_{v,j}. All local noises may be nonunital and have arbitrary dominant unitary carriers. Assume a global sequence p=p_n>0 and constants c0,C0>0 such that at every layer in the analyzed circuit,

    0≤p_{v,j}≤C0 p,    Σ_v p_{v,j}≥c0 n p,
    a=ln(1/p)=Θ(ln n),    np a ln a→0.

Set cumulative physical entropy

    E_t=Σ_{j=1}^t Σ_v S(J_{v,j}).

If E_t/n→c∈(0,∞), c≠2 ln d, then complete min/restart/τ half diamond distances converge in probability to 1 for c<2 ln d and 0 for c>2 ln d. Choi upper alone needs np a→0. For time-stationary heterogeneous N_v, threshold t*=2n ln d/Σ_v S(J_v). A fixed positive fraction of sites may be noiseless, and arbitrary time variation is allowed under the per-layer average lower bound. No claim if max-to-average ratio diverges or noisy layers are arbitrarily clustered with long clean intervals.

## 1. Grouped local noise impurity, including zero

The exact idle grouping from the partial-matching notes still applies to compositions of at most b consecutive, now possibly different, deterministic local channels on the same site. If N_i=Ad_{U_i} M_i are their dominant carrier reductions, M_i−Id=O_d(p_i), F_e(M_i)=1−p_i+O(p_i²), then composition is a deterministic carrier product followed by product of local conjugates of M_i. Expanding its fixed-length product, entanglement fidelity is 1−Σ p_i+O((Σp_i)²); top Choi eigenvalue differs from this diagonal value by the same quadratic order (one-dimensional Schur gap). Hence grouped impurity ~p_l=Σ_{physical slots in group} p_{v,j}+O((Σ p_{v,j})²). In particular for nonzero sum and small p, ~p_l comparable to sum, no uniform pointwise lower required. If sum=0 every local channel is unitary, grouped residual identity and ~p_l=0 exactly. Grouped ~p_l≤C p. After-active grouping leaves initial idle product Γ with O(np) diamond residual from unitary; before-active grouping leaves terminal product G with ||G(I)||≤exp(O(np)); carrier moves all deterministic.

For every 0≤x≤C p, fixed d gives S(J)=x ln(1/x)+O_d(x), with 0 ln(1/0)=0. Write x ln(1/x)=a x+p (x/p) ln(p/x); the second term has magnitude ≤C' p because y ln(1/y) bounded on [0,C]. Thus

    E_t=a Σ_{v,j} p_{v,j}+O(nt p),
    μ=Σ_grouped ~p_l=Σ_{v,j} p_{v,j}+O(nt p²+n p)∼c S, S=n/a,
    E_t/n→c implies t=Θ(1/(p a)).

The average lower and upper ensure all these relations; grouped Mloc=Θ_b(nt) by edge coverage, including locations with zero grouped impurity. In particular μ≥c' Mloc p and max ~p_l≤C p. Removing prefix T=o(t) costs at most O(n T p a)=o(n) physical entropy, so suffix preserves fixed slack.

At a grouped site with ~p_l=0 choose any arbitrary normalized jump category for notation (its scalar physical weight is zero), and nojump residual identity; local defect algebra trivial. At nonzero but very small grouped impurity all canonical formulas normalize by its own value, with constants uniform because fixed d and usual ||Q||≤d ~p_l.

## 2. Heterogeneous first exit and count regularity

The exact diagonal relative covariance for after-active grouping remains valid as in idle-site proof. Physical pattern Bernoulli rates ~p_l independent scalar weights, actual conditional CP maps not assumed TP, expected trace of each normalized grouped category pattern equals one by fresh active pair exact first moments. Count mean μ∼cS with max rate Cp, so count tail and endpoints exp(−ΩS). Same-history temporal crowd uses radius 2L0, L0=A ln n; disjoint pair estimate uses only max rate Cp and Mloc n L0, so when ρ=np L0→0 choose δ=[ln(1/ρ)]^-1/2 and crowd bound exp(−ωS) including forced location. Exact multivariate first uniform leakage at location l is ~p_l²(x_l−1)(y_l−1) w_l, with bounded normalized coefficient; zero rate yields zero. Product coefficient bound g_l has marginal rate ~p_l+O(~p_l²), still mean μ+o(1), max Cp, independent across locations. Thus same insertion-boundary cancellation yields centered q-scaled first exits exp(−ΩS), no uniform lower rates used.

## 3. Weighted conditional counts with zero odds

Let heterogeneous odds r_l=~p_l/(1−~p_l) in [0,Cp], total W=Σ r_l≥c Mloc p. Conditional k-subset weight proportional to Π r_l. Lower bound elementary symmetric normalizer without min rate: ordered distinct draws with weights r_l have total k! e_k(r). Sampling with replacement, collision probability ≤binom(k,2) max r_l/W=O(k²/Mloc)=o(1) for k=O(S). Hence

    k! e_k(r) ≥ (1−o(1)) W^k.

Therefore any conditional k-subset probability ≤(C p)^k k!/[(1−o(1)) W^k] ≤C'^k/binom(Mloc,k). Two independent histories compare profile weights to uniform reference by C^(k+l) as before, even zero rate. For scalar baseline overlap need sharper bound: conditional on A⊂F of a weighted l-subset, remove A, and let remaining size L=l−|A|. For any available i,

    e_L(r_{remaining excluding i}) ≥ (W−(|A|+L)r_max)/L · e_{L−1}(r_{remaining excluding i}).

This follows by summing over all L−1 subsets and adding unused sites, exactly as prior elementary symmetric identity. Since l=o(Mloc), W−l r_max≥W/2 for large n. Conditional inclusion probability ≤r_i L/(W/2)≤C l/Mloc. Iteration over j prescribed sites gives (C l/Mloc)^j (if conditioning event has zero probability, that original inclusion probability is zero and bound trivial). For overlap s=|E∩F| given any E size k, E binom(s,j)≤binom(k,j)(C l/Mloc)^j and E C2^s≤(1+C3 l/Mloc)^k=1+O(S p). Thus exact stochastic noncentered baseline retains 1+O(S p), not C^m, despite zero rates.

## 4. Joint weighted row count and endpoint norms without a lower rate

Because odds can be arbitrarily small, conditional row-assignment density need not be uniformly bounded. Instead keep assignment weights together with endpoint factors, a strengthening of the no-density profile counting.

Choose common algebraic defect mixture bounds w0=1+C p², w1=1+C p, w2=C for all grouped sites, with signed defects normalized as contractions. Then choices of defect category conditional on physical types can be taken same independent probabilities at every site, actual local matrices site-dependent. For fixed counts, time profile and row type multisets (physical history color/category, algebraic defect choice, no mark or power conditioning), every assignment raw physical weight is product of its local odds, times fixed common defect probabilities. Normalize global count weights by e_k e_l. Factor out these global normalizers, the constant defect probabilities and scalar multipliers (depending only counts types); the remaining row assignment weights w_A factor across rows and satisfy 0≤w_A≤(C p)^(number of original history memberships in row). The uniform reference raw weight can be taken p^(that number); hence each w_A bounded by C^j times same reference weight, where j is total spectral events in row (overlap membership ≤2, so C^j harmless). The product of global normalizers relative to uniform reference is bounded by C^(k+l) from section 3. Good regularity depends only row profiles, so restriction does not break the row factorization.

For a row of j endpoint-good events among n_row active sites, define UNNORMALIZED weighted endpoint vector sum Σ_A w_A A_row v (or adjoint). Group assignments by unordered site set S. Unprojected individual A_row δ0 supported exactly on nonzero labels at these j sites because any original good nonzero translation and any 00 signed ghost has zero identity-to-identity entry; ghost D00=(L00−I)/(C p²) remains such even when ~p_l varies, and zero defect simply zero vector. Each local contraction norm≤1. For fixed S there are at most C^j type assignments, so sum weights at S ≤C^j w_ref where w_ref is common reference raw row weight. Distinct sets orthogonal. Consequently

    ||Σ_A w_A A_row δ0|| ≤ C^j w_ref sqrt(binom(n_row,j)).

Restoring Π and v adds at most count·max weight·exp(O(j))/sqrt(q), negligible compared with the right side since binom(n_row,j)≤exp(o(n)), j≤m=o(n). The same for adjoint. Thus compared to ordinary row count factor w_ref n^j, each endpoint saves n^-1/2, since sqrt(binom(n_row,j))≤n^(j−1/2). Singleton scalar penalty C^j/q pointwise unchanged, multiply by total row weight≤C^j w_ref n^j. Nonendpoint rows use contraction bound times same total weight. This is valid even if almost all assignments have zero probability, because we never divide by conditional profile weight: the unnormalized row sums are exactly what multiply after row-factorization and Q/E expansion. More formally, global weighted profile probability times product of conditional row matrices equals fixed global scalar normalization times product of their unnormalized row matrices; if profile probability zero the whole term vanishes. Thus signed cancellation operates before absolute profile weight domination and is not invalidated by heterogeneity.

All no-density timing count proceeds exactly with C^m overhead, Mloc=Θ(nt), denominator binom(Mloc,m)≥Mloc^m/(2m!), physical count weights averaged ≤1. The overlap/one-sided/ghost probability bounds can use uniform reference after factoring local raw weights as above, with C^(k+l) overhead, since reference conditional k,l subsets and algebraic defect choices uniform. Crucially this overhead is exp(O(S)), absorbed only in nonuniform complement, never in scalar baseline.

## 5. Choi spectral compensation and threshold

Apply prior ghost endpoint deficit h−c_g≤L+1.5g+d_bad/2+2.5crowd. All powers use global p, m/Mloc=O(p), m/t=O(np); ghost weighted sum exp[C Mloc p² p^.5 (2+n²p)^1.5]=exp[O(S(p(2+n²p))^1.5)]=exp(o(S)), one-sided compensation p(2+n²p)→0, crowd factor exp(o(n)), long gaps n^-4. Main no-singleton q p^floor((k+l)/2) exp(o(n))=exp(−Ωn) because k,l≥c_-S with c_->2 ln d. Singleton terms exp(−Ω(S ln(1/(np)))) and q^-1 exp(O(S)); ghost tail q(Cp)^k_-; first exit exp(−ΩS). Thus centered Choi exp(−ΩS), physical tail only in expected trace. Noncentered stochastic positive domination uses uniform common error bounds per site and splits 00 uniform translation into zero/nozero; exact baseline weighted-overlap bound section 3 gives 1+O(S p). Noncentered output closure, initial idle Γ transpose CP and final carriers as before. All only needs np a→0.

## 6. Operational comparison with sparse nonzero rate slots

Before-active grouped representation of prefix gives local paired residuals with total paired impurity s_e equal sum of grouped impurities on its two sites (≤C p, possibly zero). Pair mean depolarization δ_e=Θ(s_e) when nonzero, zero else. Local Loewner variance proof uses actual fluctuation norm O(s_e), E D²≤C s_e² Edev versus mean Kadison ≥c s_e Edev; hence E D²≤C s_e V≤C p V without needing δ_e≥c p. If s_e=0 residual identity deterministic. All nonlinear resolvent concentration applies uniformly across these variable steps with global p.

Choose m0=max(C0 n,C2 ln a/(np)) and r=ceil(C1 ln a), T=o(t) as in idle-site proof. In each physical comparison block of m0 rows, sum δ_e over active slots ≥c n m0 p−O(n b p) from per-layer physical sum lower and grouping, because at most O(nb) physical slots moved across each block boundary, each impurity≤C p. Thus total ≥c' n m0 p for large n; at most n m0/2 pair slots each δ_e≤C p. It follows at least c'' n m0 slots have δ_e≥c''' p: otherwise split total sum into high slots ≤C p each and low slots ≤c'''p, choose c''' small enough. On these eligible high slots split exact depolarization into fixed common base δ_base=c'''p/2 and residual as prior; all other slots residual only. Base fault count mean ≥c n m0 p≥c ln a, zero-fault probability→0. Conditional on all other base+residual faults, selected base fault uniform over remaining eligible slots. Fictitious full uniform eligible slot average row weight≤C/m0 because total eligible≥c n m0; rows can be zero. As in no-density refinement choose arbitrary fictitious traceless Weyl at zero rows solely for domination by uniform time average; background deterministic unitary faults absorbed into active gate laws. Distinguished high trace lemma, comparison-only multiplicative clipping and global resolvent then give actual witness op→0 exactly as before, despite local zeros and arbitrary heterogeneity. Terminal G means original trailing noise product, normalized trace amplification exp(O(np)), no dependence on prefix gates. Suffix Choi witness independent prefix.

## 7. Lower, operational link and scope

Above entropy subtract T=o(t) prefix; physical entropy removed o(n), actual suffix centered and noncentered results hold. Uhlmann cap-four witness, resolvent pretransform and comparison clipping give full reference complete replacement by suffix restart; triangle gives actual restart and τ, min≤. Below entropy count mean about cS, keep k≤c_+S<2 ln d S, rank ≤Σ binom(Mloc,k)(d²−1)^k=exp((c_++o(1))n), trace tail exp(−ΩS), deterministic output marginal cap exp(O(S))τ because total grouped p≤O(S). Arbitrary comparator trimming proof from idle-site note gives uniform Bell-input lower→1. Initial idle product residual diamond O(np), final carriers harmless.

This candidate includes heterogeneous sites with no pointwise positive lower rate and arbitrary deterministic time-dependent local channels, but needs per-layer average lower and global max scale. It does not reach stronger noise p≈1/(n ln n), does not handle adaptive gate/noise dependence, and is not a fixed-noise result. Pending root independent audit. Historical priority unconfirmed. AI-assisted research.

