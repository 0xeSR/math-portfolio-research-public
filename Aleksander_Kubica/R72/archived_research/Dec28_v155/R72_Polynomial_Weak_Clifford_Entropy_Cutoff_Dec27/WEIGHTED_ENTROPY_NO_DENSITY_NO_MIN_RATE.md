# Weighted cumulative entropy cutoff without any minimum nonzero rate or noise-density hypothesis

December 28, 2026. Candidate strengthening intermittent proof R72_INTERMITTENT_SPACETIME_ENTROPY_CUTOFF_DEC28.md. Allows arbitrary site-time rates in [0,Cp], no lower average, and arbitrary physical depth, under a precise information-scale concentration condition. Replaces nonzero location counts with continuous weighted measure in collision proof and noise-volume prefix. The added condition is necessary to exclude domination by ultra-rare rates at a different information scale; no claim beyond it.

## Statement

Fix d,b and arbitrary connected graphs with deterministic partial matching schedule using every edge every b layers, independent exact local two-design gates. Deterministic arbitrary local CPTP N_{v,j} after every layer including idle sites, impurities x_{v,j}=1−λ_max J_{N_{v,j}}. Let global p>0 with all x≤C p, a=ln(1/p)=Θ(ln n), np a ln a→0, and assume

    Σ_{v,j} x_{v,j} ln_+(p/x_{v,j}) = o(n)          (I)

with zero summands at x=0. Let E_t=Σ S(J_{N_{v,j}}) and E_t/n→c∈(0,∞), c≠2 ln d. Then all min/restart/τ complete half diamond distances tend in probability to 1 below c=2 ln d and 0 above. Choi upper alone needs np a→0. Physical depth arbitrarily large finite; no minimum nonzero rate, no per-layer or total-average density lower. Noise supports and rates deterministic, no adaptive dependence on gates.

Why (I): fixed local d entropy S(J)=x ln1/x+O(x). For x≤Cp, negative part x ln(p/x)≥−x ln_+ C. Therefore E_t=a Σx+Σ x ln(p/x)+O(Σx). By (I), E_t/n→c implies total physical impurity P=Σ x∼c S where S=n/a. Conversely this is the one effective logarithmic information scale. Lower proof below uses (I) for typical rank rather than assuming a bound on total number of locations.

## 1. Grouping and weighted location measure

Exact idle grouping and deterministic carrier absorption as previous partial matching notes. Each grouped impurity y_i is s_i+O(s_i²), s_i=sum physical impurities in its at most b slots, so y_i≤C' p and relative approximation uniformly for s_i>0, exact zero if s_i=0. Initial/terminal idle product involves ≤nb slots, carrier residual diamond/trace cost O(np). Grouped total Σ_i y_i=P+O(pP+np)∼cS. Grouping also retains condition (I): merging up to b rates changes Σ x ln1/x by at most (Σx)ln b, plus quadratic impurity corrections bounded O(p E_t)=o(n), since s_i² ln1/s_i≤Cp·s_i ln1/s_i; hence Σ grouped y_i ln_+(p/y_i)=o(n). Equivalently direct monotonicity bound y_i≈s_i and for each group s_i ln_+(p/s_i)≤Σ x ln_+(p/x). No lower grouped rate assumed. Pure unitary groups omitted from noise event arrays (active ideal gates still).

Define odds r_i=y_i/(1−y_i), choose fixed C_* so ν_i=r_i/(C_* p)∈[0,1]. Total weighted measure W=Σ_i ν_i=Θ(S/p), effective depth t_eff=W/n. Let n_j^w=Σ_{i in physical row j} ν_i≤n, Σ_j n_j^w=W. Actual number of locations and depth may be enormous, not used in counting.

## 2. Count regularity, first exits, and exact uniform baseline

Actual scalar physical pattern weights independent Bernoulli y_i, expectation of normalized Kraus category trace one by after-active exact first moment, as previous. Count mean ∼c S. Above entropy good count in [c_-S,c_+S] (2 ln d<c_-<c<c_+) with exp−ΩS tails and endpoints. Temporal crowd: radius 2L0, L0=A ln n. Sum of probabilities of all potential unordered close occupied pairs bounded C (Σ y_i) n p L0=O(S n p L0). Thus l disjoint close pairs probability sum ≤(C S n p L0)^l/l! (drop disjointness only in deterministic sum; actual product probability valid on disjoint pairs). Crowded B≥δS implies l≥δS/3 disjoint pairs as prior. Set ρ=np L0→0 and δ=[ln(1/ρ)]^-1/2→0; bound exp(−Ω(δS ln(δ/ρ)))=exp(−ωS). Forced one-location variant remove at most one pair, same exponent. Marginal rates y_i+O(y_i²) satisfy identical total/max bounds so uniform insertion boundary exp−ΩS. No actual location-count factor in pair enumeration.

Multivariate first uniform leakage local y_i²(x_i−1)(z_i−1) factor exact, local product coefficient g_i total mass exp(O(Σ y_i²))=1+O(S p), normalized marginal rates y_i+O(y_i²). Good indicator discrete difference cancellation as prior; q-scaled total exits ≤C Σ y_i² exp−ΩS=exp−ΩS. All actual omitted CP paths paid by expected Choi trace.

Weighted conditional k-subset normalization: e_k(ν)≥(1−o(1))W^k/k!, because iid draws with normalized weights ν_i/W collide with probability≤binom(k,2)/W=O(S²/W)=O(np/a)→0. Upper e_k≤W^k/k!. The same bound for odds r_i, scaled. For exact noncentered scalar baseline need overlap exponential moment: conditional on A of size j prescribed occupied in weighted l-subset, remaining L=l−j. Elementary symmetric identity on remaining excluding candidate i gives e_L≥(W−(l+1)ν_max)/L times e_(L−1), at least W/(2L) times, since l=o(W). Therefore conditional inclusion probability ≤2L ν_i/W≤2l/W; iterating over s prescribed sites gives (2l/W)^s. For overlap s of independent weighted k,l subsets, E C^s≤(1+C'l/W)^k=1+O(S p). Other scalar multipliers local w0_i=1+C y_i², w1_i=1+C y_i, w2=C; product w0≤exp(O(S p)), product w1≤exp(O((k+l)p))=1+O(S p). Hence noncentered stochastic uniform baseline remains (1+O(S p))/q, no inflated factor from heterogeneous profile.

## 3. Direct weighted signed expansion and event measure normalization

After-active relative covariance diagonal and gate heatbath gap unaffected. Local signed category decomposition with actual y_i: projected L00,i=Id+O(y_i²), L10/01,i=nonzero Weyl translation mixture + O(y_i), L11 bounded. Choose local multipliers above and corresponding algebraic probabilities of ghost 00 defect ≤C y_i² and one-sided defect ≤C y_i; normalized defect contractions. For y_i=0 all terms identity; jump category scalar weight zero. Signed 00 defect identity diagonal exactly zero. Keep nonzero translation mixture intact, no conditioning marks.

Fix typical original counts k,l. Let s common overlap, d_bad one-sided defect, g ghost, m=k+l−s+g total event locations. For fixed categorized event set U, |U|=m, conditional weighted physical history probability has normalization e_k(ν)e_l(ν); original membership product contains ν_i once per history, twice for overlaps. Bound ν_i²≤ν_i. Each one-sided defect algebraic choice contributes ≤C p (ignore extra ν_i), each ghost contributes ≤C y_i²≤C p² ν_i (use y_i≤C p ν_i, ν_i≤1). Factor all multiplier/no-defect probabilities ≤C^m (w0 sum exp(O(Sp))). Thus raw coefficient magnitude is bounded by

    C^m [k! l! / W^(k+l)] p^(d_bad+2g) Π_{i∈U} ν_i,

using e_k,e_l lower bounds. IMPORTANT signed row amplitudes must be averaged with their true raw weights before absolute bounding. The displayed majorant factors over each row and each assignment, and section 4 bounds unnormalized weighted row sums including endpoint norms, so no invalid cancellation from pointwise coefficient domination is assumed. Remaining local actual multipliers/no-defect scalar factors also factor by location: global product w0_i and ghost-nochoice can be factored into common scalar, with local category ratios bounded by constants; all nonnegative and absorbed into C^m raw row weights. Exact local signed matrices bounded as above.

Compare resulting m-event weighted timing count to normalization W^m/m!. Let r=k+l and m=r−s+g. Since k!l!≤r!,

    k! l!/m! ≤ r!/(r−s+g)! ≤ r^s/g!.

Indeed r!/(r−s)!≤r^s and (r−s+g)!/(r−s)!≥g!. Consequently the total raw prefactor relative to normalized W^m/m! timing count is bounded by

    C^m (r/W)^s p^d_bad (W p²)^g/g!
      ≤ C^m (C p)^s p^d_bad (W p²)^g/g!.

This reproduces exactly prior overlap/one-sided/ghost probability compensation without requiring uniform or comparable nonzero rates. Number of event type assignment choices ≤C^m from constant categories, counted in C^m. Ghost tail g≥k_-: conditional on physical subsets, ghost choices independent probabilities ≤C y_i², total≤C S p. Union binomial bound ≤(C S p/k_-)^k_-≤(Cp)^k_-; multiply scalar multipliers expectation via sharp overlap and q, exponential in n. On g<k_- m=O(S)=o(n).

## 4. Unnormalized weighted row endpoints and effective timing

For a fixed row event-type multiset with j events, raw assignment weights have the form nonnegative a_A≤C^j Π_{i∈site set A} ν_i times common per-row scalar already factored. Local maps depend on site but all contractions; weights exactly factor across rows (location product, good indicator depends only original times/type counts). Sum unnormalized row matrices BEFORE applying absolute endpoint bounds. This is valid directly in Q/E expansion because independent row sums factor, with no conditional density needed.

If endpoint-good row, unprojected product applied to δ0 (or adjoint) supported exactly on nonzero labels at the j occupied sites, norm≤1. For fixed unordered site set, at most C^j type assignments, total raw weight≤C'^j Π ν_i. Distinct sets orthogonal, hence unnormalized endpoint vector norm≤

    C^j sqrt(Σ_{|A|=j} (Π_{i∈A} ν_i)^2)
    ≤ C^j sqrt(Σ_{|A|=j} Π ν_i)
    ≤ C^j sqrt(n_row^w) n^(j−1).

Last uses weighted elementary symmetric ≤(n_row^w)^j/j!≤n_row^w n^(j−1), and harmless loosened exponent n^(j−1). Projection-v correction per assignment ≤exp(O(j))/sqrt(q) times its weight. Total row weight ≤C^j e_j(ν_row), and e_j≤binom(n,j)=exp(o(n)) since j≤m=o(n), so correction negligible versus sqrt(e_j) (if e_j<1 even easier); thus endpoint bound survives. Singleton scalar C^j/q pointwise from exact zero return plus Π/v expansion, weighted sum ≤C^j n_row^w n^(j−1)/q. Nonendpoint row mass≤C^j e_j≤C^j n_row^w n^(j−1), or ≤C^j n^j.

For each fixed spectral cluster descriptor and start row s, use same effective timing bound as intermittent note with n_row replaced by continuous n_row^w. Pure endpoint-good nonsingleton cluster weight≤C^m_C sqrt(n_s^w n_(s+Δ)^w) n^(m_C−2), sum over start s ≤C^m_C W n^(m_C−2) by Cauchy–Schwarz, independent actual depth. Bad cluster or singleton starts sum W n^(m_C−1), singleton extra q^-1. Sum cluster starts with descriptor-multiset factorial as proved in intermittent note (retain only symmetric total constraints after regularity deficit, label repeated descriptors, sort distinct starts, divide Π multiplicities). Internal physical E-gap weights summable over all positive lengths, long gaps n^-4; graph gap uses real time. Relative to normalization W^m/m!, get same

    (m!/c!) t_eff^(-(m−c)) n^(-c_g) q^(-c1) n^(-4L).

All combinatorial/type constants C^m. This expression combined with section 3 raw prefactor is the exact weighted analogue of the prior signed cluster estimate.

## 5. Choi entropy compensation

G_orig=k+l−2s−d_bad, G=G_orig+g, h=floor(G/2). Ghost endpoint classification, original same-history crowded runs yield h−c_g≤L+1.5g+d_bad/2+2.5 crowd unchanged. Given W=Θ(S/p), m/W=O(p), m/t_eff=O(np), ratio missing good cluster ≤C(2+n²p). Long gaps and crowd paid as before; s+d_bad+h≥floor((k+l)/2)+(d_bad+g)/2−1. Main no-singleton q p^floor((k+l)/2) exp(o(n))=exp−Ωn; ghost weighted sum exp[C W p² p^.5(2+n²p)^1.5]=exp[O(S(p(2+n²p))^1.5)]=exp(o(S)); one-sided p(2+n²p)→0. Singleton and tail bounds unchanged, first exit exp−ΩS. Hence true centered Choi exp−ΩS expected. Noncentered stochastic domination uses site y_i, positive uniform baseline section 2, 00 ghosts split identity/nozero translation; same weighted complement proof (nonnegative stochastic still easier). Initial/final carriers restored. No assumption on actual t or minimum rate.

## 6. Prefix by impurity mass and weighted distinguished faults

Choose r=ceil(C1 ln a), target physical impurity mass B0=max(C n² p,C' ln a). Partition deterministically from input into r consecutive blocks each reaching physical cumulative Σ x≥B0; overshoot≤C n p each. They exist since r(B0+Cnp)/P=O(np a ln a+a(ln a)^2/n)→0. Physical prefix depth arbitrary, but removed entropy o(n): leading a×removed impurity o(n), entire extra positive log-scale entropy is o(n) by (I). Thus suffix preserves entropy slack and (I). Each block of physical depth≥B0/(Cnp)≥C'' n. Before-active grouping shifts at most O(nb) original physical slots across each boundary, impurity error O(np), so comparison pair depol odds mass per block W_block=Θ(B0) (relative grouped impurities accurate O(p)); no rate floor. Each slot has depol nonidentity pair Weyl probability η_i≤C p, odds w_i=η_i/(1−η_i)≤C'p, sum W_block. Zero total fault probability exp(−Ω(B0))→0.

Condition total fault count K≥1, then choose one actual fault uniformly among K and reveal all other K−1 locations and marks. Given these others, its remaining location law is proportional to odds w_i on unselected slots: probability of full Bernoulli subset conditional count proportional Π odds, and uniform designation contributes same 1/K for every completion. Its mark independently uniform nonidentity. Compare to fictitious full odds-weighted location law; excluded mass ≤(K−1) max w_i/W_block. Average over K yields ≤C p because E K≤W_block. All other fixed unitary Weyl faults absorb into ideal gates, preserving exact design laws. No need common-base split or any eligible rate lower. Zero-fault and excluded weighted-location differences scalar cap costs.

Now partition chronological physical rows into fixed j0 bins of equal odds mass W_block/j0 (round boundaries to rows, maximum row mass Cnp) and trim final L=C_gap n physical rows of each, including final to guarantee fresh terminal stretch. Removed total mass ≤C j0 n² p, arbitrarily small fraction by choosing C in B0 large. Each retained bin nonempty mass W_block/j0+O(n p+n²p), and coefficient ≤2/j0. One sample per retained bin drawn according to its weighted odds, mark independent; any consecutive sample times separated ≥L, latest terminal stretch ≥L. Weighted average ≤(2/j0) sum PSD samples, same conditional fresh mean via exact design global gap and traceless mark. High tail normalized trace Chernoff with θ=u/2 (PSD cap1 trace e^-u) gives gain g0>1 by choosing j0 large, trim/exclusion/zero-fault scalar loss small. Thus each comparison block Y≤Rcap I/4+H, E τ H/Rcap≤e^-g0u, exactly as intermittent note. Comparison clipping r blocks multiplicative exponents, then nonlinear resolvent entire physical prefix (variable local fluctuation variance ≤C p H as heterogeneous note) yields actual witness op→0. This works for arbitrarily small nonzero odds or arbitrarily long sparse support, since mass partition, not location count.

## 7. Lower bound via typical INFORMATION, not count of available locations

Below entropy c<2 ln d, physical grouped Bernoulli fault history F has scalar probability w(F)=Π_{i∈F} y_i Π_{i∉F}(1−y_i). Typical count ≤c_+ S for fixed c<c_+<2 ln d with exp−ΩS tail. Its self-information satisfies

    −ln w(F) = Σ_(i∈F) ln(1/y_i) + Σ_(i∉F) ln(1/(1−y_i))
              ≤ a |F| + Σ_(i∈F) ln_+(p/y_i) + O(Σ_i y_i).

The extra positive sum has expectation Σ y_i ln_+(p/y_i)=o(n) by grouped (I); Markov makes it o(n) in probability (choose deterministic tolerance o(n) tending above expectation, or fixed arbitrarily small fraction n). Nojump term O(S)=o(n). Choose fixed ε small with c_++2ε<2 ln d. Keep histories with count≤c_+ S and self-information≤(c_++ε)n; their scalar total probability→1. There are at most exp((c_++ε)n) such histories since each has probability≥exp(−(c_++ε)n), even if location universe huge. Each has ≤(d²−1)^(c_+S)=exp(o(n)) Kraus marks. Expected normalized actual CP tail trace equals scalar omitted probability=o(1), hence kept Choi support rank ≤exp((c_++2ε)n) and actual J mass→1 in probability. Output deterministic cap exp(O(Σ y_i))τ=exp(O(S))τ. Apply same arbitrary comparator eigenvalue trim and Bell test from idle-site note with remaining entropy slack; uniform lower→1. Initial idle product residual O(np), deterministic carriers harmless. This lower avoids impossible substitution of effective weighted count W into binomial number of physical locations.

## Status

All new weighted mechanisms are candidate proofs awaiting root independent audit; they build on prior accepted resolvent, ghost-endpoint, and partial-matching components. Main extension removes every density or minimum-rate hypothesis, retaining only global information-scale condition (I) and upper weak-noise p scale. It does not allow genuinely different information scales contributing order n entropy; in that regime Poisson mixtures or multiscale critical fluctuations may change the threshold. No historical priority, formal verification, or fixed-noise theorem claimed. AI-assisted research.

