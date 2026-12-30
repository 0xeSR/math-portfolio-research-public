# Ghost endpoint refinement and logarithmic number of comparison blocks

December 28, 2026. Candidate improving near-β=1 joint exact entropy threshold. Builds on TEMPORAL_REGULARITY_NONUNITAL_CENTERED.md, GHOST_CLUSTER_REFINEMENT_CHOI_BETA_ONE.md, and /agent_notes/R72_RESOLVENT_DISSIPATIVE_COMPLETE_BETA_ONE_DEC28.md. The new ingredients are (i) treating 00 ghosts as endpoint-good events using an exact vanishing diagonal coefficient, and (ii) applying a multiplicative spectral clipping tree to the unital comparison prefix only.

## Precise claim

Under the fixed dimension d, even n, connected constant-coverage graph and full independent exact 2-design matching hypotheses of the preceding notes, with arbitrary homogeneous CPTP N_n and Choi impurity p, set p=1/(n f), ln f=o(ln n), a=ln1/p∼ln n, S=n/a. Assume f/(a ln a)→∞. Then for t p a→c∈(0,∞), c≠2 ln d, the full min/restart/τ complete half diamond distances converge in probability to 1 below 2 ln d and 0 above. In fact the centered and noncentered Choi upper alone requires just f/a→∞. This would extend exact entropy forgetting down to p=o(1/(n ln n lnln n)) along subpolynomial f. No claim at the endpoint or stronger noise.

## 1. Exact zero coefficient of the normalized nojump defect

Use the canonical carrier-removed residual N with dominant Kraus K0=(I−Q)^(1/2), normalized by A0=K0/(1−p)^(1/2). The normalized trace of A0†A0 is exactly 1. In the local relative-Kraus squared transfer matrix L00 on Weyl labels, the entry (identity,identity) is |Tr(A0†A0)/d|²=1. Therefore the normalized signed defect D00=(L00−I)/(C_d p²) has identity-to-identity entry exactly zero. It is a contraction in Euclidean label norm by prior local expansion and suitable fixed C_d. It and its adjoint map the local identity basis vector into the subspace of nonidentity labels, with norm at most one. Fixed local dimension also bounds its induced ℓ1 and ℓ∞ norms by constants. A good one-sided translation T_w, w nonzero, has those same endpoint properties. They differ in that D00 need not preserve the uniform vector, so its projected global version Π D00_e Π must still include the complement projections.

We call every nonzero good translation and each 00 ghost endpoint-good; arbitrary one-sided defects and actual common overlaps remain endpoint-bad. Ghosts remain uncolored because they are not actual physical original fault events in either history.

## 2. Endpoint-good row estimates, including complement projections

Fix a time row with j distinct occupied event sites, all endpoint-good, and condition on the row multiset of local types and marks. The within-row assignment is uniform by the exact permutation argument in the temporal notes, even after restricting physical original histories to good-time regularity (which depends only their times/type memberships). Different rows remain conditionally independent. At fixed assignment let A_i be the embedded unprojected contraction for local event i (translation or D00, acting identity on all other labels), and A=A_j…A_1.

Let q=d^(2n), u=q^(-1/2) 1 uniform unit vector, Π=I−uu*, and v=(δ0−u/√q)/√(1−1/q). For each endpoint-good local event the identity-to-identity entry is zero. Hence Aδ0 is supported on global labels which are nonidentity at exactly the j event sites and identity elsewhere, with norm≤1. The same holds A*δ0. Distinct unordered j-site sets give orthogonal supports, so the average over assignments obeys

    ||E_assignment A δ0||, ||E_assignment A* δ0|| ≤ binom(n,j)^(-1/2) ≤ n^(-1/2)

for 1≤j<n. This bound includes averaging over local-type permutations because for a fixed unordered site set its conditional average has norm at most one and stays in the same support.

Restore projected factors: P=Π A_j Π…Π A_1 Π. For any consecutive product of l≤j local unprojected factors, ||A_l…A_1 δ0||_1 and the analogous adjoint norm are ≤C^l (tensor-embedded fixed local ℓ1/∞ norms). Therefore its overlap with u is ≤C^l/√q. A telescoping replacement of each Π by I when applied to δ0 incurs norm at most (j+1) C^j/√q: each omitted projection on an unprojected suffix product gives this small overlap, and the remaining projected factors are contractions. Also ||v−δ0||=O(q^-1/2). Since j≤m=O(n/a)=o(n), the total exp(O(m))/√q is o(n^-1/2). Thus the averaged row matrix T satisfies

    ||T v||, ||T* v|| ≤ 2/√n

for large n. No exact commutation of the global projections is assumed.

For a singleton good row, need the stronger scalar penalty. Expand P by substituting Π=I−uu* and v=(δ0−u/√q)/√(1−1/q). The unprojected term <δ0,Aδ0> is exactly zero due distinct involved sites and each local identity entry zero. Every other term has two small endpoint factors: if a term contains one or more uu*, each exterior consecutive product contributes overlap at most C^j/√q against δ0, while if an endpoint is u its expansion already contributes 1/√q. Middle factors between u vectors have norm≤1. If no uu* appears but at least one endpoint expands to u, the same two small factors come from that coefficient and the opposite δ0 overlap, or from both endpoint coefficients. There are at most 4·2^(j+1) terms; normalization (1−1/q)^-1≤2. Hence

    |<v,T v>| ≤ C'^j/q.

The constants are independent of j and n, and the C'^m overhead is admissible in the weighted cluster expansion. The row estimate also holds for general fixed d. Mixed rows with any endpoint-bad event still use only contraction norm≤1.

## 3. Weighted ghost cluster count

Keep actual physical-history crowded radius 2L0 (L0=A ln n). Because np L0=O(a/f)→0, choose δ=[ln(1/(np L0))]^-1/2→0. The exact disjoint-close-pair estimate and one-forced-event variant give exp(−ω(S)) crowded tail, so good-history insertion boundary remains exp(−Ω(S)); first-exit cancellation unchanged. All physical good category weights remain unnormalized CP; never assume TP of conditional pattern maps.

Let G_orig=k+l−2s−d_bad be number of original good events, g number of signed 00 ghosts, and Bd=s+d_bad number of endpoint-bad events. Define endpoint-good count G=G_orig+g and total m=G+Bd. Every original event classified exactly once, common overlap belongs to both physical histories, ghosts to neither. On g<k_- we have m=O(S)=o(n), m/t=O(1/f), m/Mloc=O(p), and denominator binom(Mloc,m)≥Mloc^m/(2m!) since m²/Mloc=O(1/(a f))→0.

Use the prior spectral Q_v/E gap expansion. Endpoint-good singleton-time clusters now cost C^j/q rather than exactly 1/(q−1); endpoint-good clusters of ≥2 rows cost C/n by section 2; any cluster containing endpoint-bad event uses only contraction. This changes constants C^m, not powers. Let c_g count endpoint-good nonsingleton clusters and c_d endpoint-bad clusters, c_d≤Bd, and h=floor(G/2). In the no-singleton case split each spectral cluster at LONG internal E gaps (>L0), then at each ghost event (remove ghosts). Resulting original runs have consecutive original-event time gaps≤L0. Sliding triples of original events force two same-history events within 2L0; with crowded count C_crowd≤2δ S, the total good events in nonclean runs is ≤5 C_crowd. Clean runs have length≤2; common overlap must be singleton since it shares a history with any adjacent original; one-sided defect can absorb at most one good event.

Count clean good-only original runs. In an endpoint-good cluster they are ≤1+L_cluster+g_cluster. In an endpoint-bad cluster at least one ORIGINAL endpoint-bad event exists, so at least one original run contains this event; clean good-only count≤L_cluster+g_cluster. Summing:

    G_orig ≤ 2 c_g+2 L_long+2g+d_bad+5 C_crowd,
    G ≤ 2 c_g+2 L_long+3g+d_bad+5 C_crowd,
    h−c_g ≤ L_long+(3/2)g+d_bad/2+(5/2) C_crowd.

The previous cluster timing bound (m!/c!)t^(-(m−c))(C/n)^c_g times long gap penalties is unchanged. Choose base c_g=h, c_d=Bd; incurs (C m/Mloc)^h. Missing c_g costs C(2+R) with R=n²p, missing c_d costs m/t≤1. Long gaps pay n^-4 each, enough for R≤n. Crowding costs exp(O(δ S ln(2+R)))=exp(o(n)). Thus no-singleton amplitude ≤C^m(Cp)^h [C(2+R)]^(1.5g+d_bad/2) exp(o(n)).

Average original overlap and one-sided defect weights (Cp)^s and (Cp)^d_bad with binomial factors costing exp(O(S)). Since G=k+l−2s−d_bad+g,

    s+d_bad+h ≥ floor((k+l)/2)+(d_bad+g)/2−1,

so p^floor((k+l)/2) is retained, excess p^(d_bad/2+g/2) pays deficits (the isolated p^-1 factor costs exp(O(a))=exp(o(n))). One-sided defect compensation p(2+R)=O(f^-2)→0. Crucial ghost weighted sum is

    Σ_g [(C Mloc p²)^g/g!] p^(g/2) [C(2+R)]^(1.5g)
      ≤ exp[C Mloc p² p^(1/2)(2+R)^(3/2)]
      = exp[O(S [p(2+R)]^(3/2))] = exp(o(S)).

Previously the ghost factor was p(2+R)^(1+1/K), forcing growing temporal radius. Here no K growth: the additional ghost good endpoint gives p^(g/2) at the base. Above entropy the q-scaled no-singleton bound is exp(−Ω(n)). Tail g≥k_- still paid directly q(Cp)^k_- via contraction. Exactly-one singleton has same bound C^m(m/t)^h after q cancellation; now h includes ghosts, which only improves after retaining at least floor((k+l)/2) powers through original defects/overlap, since p≤1/f and m/t=O(1/f). Ghost sum without weights costs 1+o(1). This term exp(−Ω(S ln f)) is enough; ≥2 singleton clusters exponential in n. Hence centered actual Choi trace remains exp(−Ω(S)).

For noncentered positive domination, prior stochastic upper transfer replaces signed defects by stochastic local T_all (uniform Weyl translation including zero) with scalar weight. At each 00 defect split T_all into its identity-translation and nonzero-translation alternatives, independently of physical history; omit zero alternative as identity, count nonzero choices as ghost endpoint-good. Conditional subsets/row assignment exchangeability persists; probability of each ghost nonzero choice ≤C p², scalar multipliers unchanged; endpoint estimates simpler (no projections needed on stochastic translations). Other arbitrary one-sided/overlap defects remain endpoint-bad. Same weighted cluster argument retains exact uniform baseline and excess o(1), so actual Choi trace to uniform goes to zero.

Thus Choi upper requires f/a→∞ only.

## 4. Comparison-only binary tree with multiplicative exponent

Now assume stronger f/(a ln a)→∞. Choose block length m0=ceil(C0 n) with a sufficiently large fixed C0 depending only d, coverage. Take r=ceil(C1 ln a) independent comparison blocks, total prefix T=r m0=O(n ln a)=o(t) because t∼c n f/a. Expected pair depolarization fault count per block is Θ(n²p)=Θ(n/f)→∞ since f subpolynomial. For the unital predictable comparison channel in physical coordinates, all blocks are independent CP bistochastic circuits with independent exact designs and pair depolarization. An omitted first noise layer (the physical frame's first ideal gate only) is harmless: its fraction of potential pair fault slots tends to zero, and all relevant block length/mean bounds unchanged. The terminal residual noise is already applied to the witness, which is subsequent input to comparison.

Use exactly the distinguished-fault high-tail lemma from TRACE_SENSITIVE_PAIR_DRIFT_BETA_FOUR_THREE.md section 3 (comparison part only): for any PSD X cap Rcap, relative normalized trace≤e^-u, independent current block gates, comparison output Y satisfies Y≤Rcap I/4+H_Y with H_Y≥0 and E τ H_Y/Rcap≤e^(-g0 u), for fixed g0>1 as large as desired by choosing fixed C0 large. This is the normalized trace Chernoff bound using a fixed sufficiently large number of residue samples, θ'=u/(2Rcap), high-tail threshold constant times cap. Excluded distinguished slots and zero-fault probability contribute scalar cap fraction o(1), not trace error. It holds uniformly for u≥c0 S/2, even u>n, as all mean and matrix mgf estimates scale in u and prefactors are constant or polynomial in n far below e^(Ω(u)). Gate laws may vary.

Clip Y exactly into low=min(Y,Rcap/2 I) and high=(Y−Rcap/2 I)_+. Both PSD cap Rcap/2 and sum Y. Trace positive part variational gives E τ high/(Rcap/2)≤2 e^(-g0 u). Choose fixed 1<g1<g0, Markov implies high relative trace exponent ≥g1 u with failure ≤2 exp(−(g0−g1)u). Low loses only ln2 since block is bistochastic, no trace amplification. The recursion iterated backwards across all r blocks splits exact actual COMPARISON outputs (not physical nonunital outputs), preserving cap sum one.

Start with transformed resolvent witness f_res(X0)−I cap one and normalized trace≤e^-c0 S, independently of prefix gates. At every branch all component exponents satisfy u≥c0 S−r ln2≥c0 S/2 for large n. Conditional union of ≤r2^r checks failure ≤2r2^r exp(−Ω(S))→0, because r=O(ln a). On success a branch with H high steps has u≥g1^H(c0 S−r ln2) (all losses can be pessimistically moved before all multiplications). Choose C1 large so H≥r/4 gives g1^H ≥a² eventually. Then u≫n because S=n/a. Poor H<r/4 branches have deterministic total assigned cap ≤Pr[Bin(r,1/2)<r/4]→0. Good branches have operator norm≤d^n cap e^-u, summed cap≤1, hence total norm→0. This is exact clipping and comparison mean-channel smoothing, no approximation per block.

Finally apply entire physical prefix once in nonlinear resolvent transport from the fixed-β note. Its uniform-depth concentration only needs np→0. Comparison witness above becomes small in norm by this multiblock proof, actual prefix witness therefore small, and Uhlmann full-reference bound gives actual full upper as before. No physical nonunital trace amplification over r blocks is invoked. Lower entropy support bound unchanged. Thus the stated joint extension.

## Scope / open

This argument does not yet cover p≈1/(n ln n lnln n), f=Θ(a), p≈1/n or β<1. Reaching these may require avoiding any global-n moment mixing prefix or refining same-history temporal crowd/spatial collision conditions. The endpoint-good ghost mechanism and comparison-only clipping are candidate proofs pending root independent written audit. Historical priority unconfirmed. AI-assisted research.

