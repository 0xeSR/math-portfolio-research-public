# Finite arbitrary interleaving of polynomial and ultraweak CPTP noise: exact nonresonant complete spectrum

December 28, 2026. Candidate extending the previously root-audited ordered ordinary-polynomial + ultraweak theorem to an arbitrary FINITE sequence of ordinary blocks and ultraweak arrays, including rare noise before, between and after ordinary blocks. Stronger ordinary weakness β>2 ensures forward nonunital operator-cap control and negligible boundary noise removal. Main mechanisms: bicomplete (effect AND output) smoothing of an interior CP Choi cap; independent O(n) ideal spacers multiply Choi purity exponents; actual dressed rare-bin cap works in both orientations. No arbitrary number of ordinary blocks, β≤2, or polynomial resonance claim. Proof focuses full perfect matchings; section 8 describes optional partial grouping with explicit constraints.

## 1. Statement

Fix local d≥2, even n connected graph, deterministic full perfect matching schedule with every edge occurring every b layers, independent active pair exact unitary 2-design gate laws, arbitrary not necessarily Clifford. Circuit consists of finitely many consecutive deterministic stages, at least one ordinary block. Ordinary block j: homogeneous local arbitrary CPTP N_(j,n), same applied on every site after its own layers, impurity p_j=n^(−β_j+o(1)), fixed β_j>2, a_j=ln1/p_j∼β_j ln n, depth t_j p_j a_j→c_j>0. Fixed finite number s ordinary blocks, define c_ord=Σ c_j; nontrivial case c_ord<2 ln d (if c_ord>2 ln d conclusion zero similarly; equality with boundary atom excluded below). Ultraweak arrays may precede, follow, or separate ordinary blocks; combine consecutive arrays. Each array arbitrary site/time deterministic local CPTP with maximum impurity n^-ω(1), total impurity poly; all arrays independent gate sets and scalar local Choi eigenvalue draws. Across ultraweak arrays total non-dominant count K has deterministic high-prob bound K_n with (K_n+1)ln n=o(n). Their total full local Choi eigenvalue self-information I_rare satisfies I_rare/n⇒Y, Pr[Y=2 ln d−c_ord]=0.

Then actual full channel all min/restart/τ complete half diamond distances tend in probability to

    Pr[c_ord+Y<2 ln d].

No prescribed clean spacers needed because β_j>2 allows deleting boundary O(n)-layer residual noise in diamond o(1). The actual distance theorem transfers through this perturbation; we do NOT claim the constructed middle CP acceptance branch remains a subchannel of the original unmodified noisy spacers. Arbitrary exact local designs, arbitrary nonunital local CPTP, arbitrary rates/scales within each ultraweak array. No claim for β_j≤2 or infinitely growing number of ordinary blocks.

## 2. Forward/backward stopped pair-twirl drift and polynomial-trace witness smoothing

### Forward operator comparison

For an ordinary homogeneous block after polar carrier absorption, residual local CPTP N=Id+O_d(p), not necessarily unital. Work in forward interaction frame relative to ideal prefix V_j=U_j…U_1. Actual X'_j=Ad_(V_j†)(physical evolved X), so fresh pair map L=Ad_(V_prev†) Ad_(U_pair†)(N⊗N) Ad_(U_pair) Ad_(V_prev), conditional independent fresh pair U. Mean B pair depolarization conjugated by prior frame, CP bistochastic. Pair adjoint comparison analogous. Sequential disjoint pair reveal as prior. Physical mean comparison translates exactly to ideal gate followed by pair depolarization (commutes with that pair gate), even in forward direction. PSD actual start 0≤X≤I, comparison cap≤I. Difference A=X_actual−Y_comparison obeys

    A_new=B(A_old)+D, E[D|past]=0, ||D||≤C p ||X_actual||.

Stop at first ||A||>η≤1; before crossing actual cap≤2, so bounded increment Cp. After stop freeze (B=Id,D=0, still predictable bistochastic drift). Conditional scalar Hoeffding meanzero Hermitian + Golden–Thompson, and scalar trace Jensen for bistochastic B, give for both signs

    Pr[sup ||A||>η] ≤2D_sys exp[−η²/(C n T p²)], D_sys=d^n,

over T physical rows (sum pair increments squared O(n T p²)). This is same matrix drift Azuma as prior, stopped to handle nonunital forward cap. If n² T p²→0 choose η→0 with η²/(n² T p²)→∞. Thus forward actual vs unital pair mean fixed PSD cap-one witness op difference→0 uniformly T, not a channel diamond approximation. For entire ordinary block t~1/(p a), n²t p²=O(n²p/a)→0 because β>2. Start X=I, comparison stays I exactly, yielding

    ||Φ_ord(I)−I||∞→0 in probability.

Similarly for any deterministic subinterval of ordinary duration ≤t, uniform probability bound. For partial grouped ordinary rates ≤C p, Σ pair-rate²≤C n T p², so same. This nearunital op bound is stronger than earlier HS output trace lemma, only in this sufficiently weak regime.

### Polynomially-small normalized trace witness

Prior comparison-only distinguished pair fault block smoothing: block length m0≥C_0 n, expected pair fault volume np m0→∞, comparison unital pair depolarization. For cap R PSD witness independent block gates, relative normalized trace≤e^-u, expected high spectral piece above R/4 ≤R e^(−g0 u) for any fixed desired g0>1 by sufficiently large fixed C_0. Proof as prior distinguishing one of many Weyl faults, absorb background unitary faults into exact designs, global gap residues, θ=u/(2R) Chernoff, scalar excluded/zero-fault costs. This works for u≥c ln n with any fixed c>0 (prefactors bounded, u→∞). Applies also FORWARD pair comparison by reversing gate order/inverses and using pair depol self-adjoint and commuting same gate; resulting reverse channel again allowed exact-design pair noise.

Choose block clipping low=min(output,R/2), high=(output−R/2)_+, both cap R/2, exact sum, low loses ≤ln2 relative exponent by comparison trace preservation; high multiplier ≥g u, for fixed 1<g<g0, failure ≤2 e^{−(g0−g)u}. Starting u0≥c ln n, choose g large such that 8 ln2/ln g<c/4, take r=ceil(8 ln n/ln g) independent blocks. Then total low losses r ln2≤c ln n/2 eventually; every branch exponent≥c ln n/2. Union over r2^r tests succeeds if g0−g chosen sufficiently large depending c,g, since r2^r=exp(O(ln n)/ln g), each fail n^{-Ω((g0−g)c)}. Good H≥r/4 branches have exponent≥g^H(u0−rln2)≫n; poor cap binomial tail→0 since r→∞. Thus comparison norm→0 for any independent cap1 witness with normalized trace≤n^-c. Take m0=max(C_0 n,C' ln n/(np)), T=r m0. Then np m0≥C'ln n or larger, T/t=O(np a ln n+a ln²n/n)→0, and

    n² T p²=O(n³ p² ln n + n p ln²n)→0

for β>2. Forward/backward actual comparison via stopped drift above transfers witness smoothing (for adjoint can use same or prior nonlinear resolvent). Hence actual ordinary prefix/suffix can smooth any independent PSD cap1 normalized trace≤n^-c, in either direction as appropriate, at o(t) depth. Constants depend on c, whichever fixed ordinary β etc. No need exponential-in-S trace for this strengthened use.

## 3. Exact dressed rare-bin cap in REVERSE orientation

Use root-audited actual CP-subchannel dressed similarity proof R72_ACTUAL_CP_SUBCHANNEL_MINIMAX_SPECTRUM_DEC28.md for FORWARD ultraweak array. It also applies to adjoints of actual normalized pattern CP maps, processed in reverse chronological bins, even though local adjoint channels may not be TP. The effect/output nearI of favorable normalized patterns swap under adjoint, so reference cap/effect assumptions valid.

Proof of reverse one-jump mean: within forward bin, normalized nojump physical blocks B_j U_j, B_j positive tensor A0. Adjoint reverse blocks are U_j† B_j (noise BEFORE reverse gate), chronological reverse ordering. At jump row j, reverse actual block U_j† B_j^jump†; relative to nojump block, multiplying inverse on left yields B_j^-1 B_j^jump†=C'_i=A0_i^-1 A_i,r† at jump site, identity elsewhere (partner cancellations). Thus factoring common final REVERSE nojump product on left gives dressed operator W_prev^-1 C'_i W_prev where W_prev is exact reverse nojump prefix through earlier reverse rows (the original later rows). C'_i family total normalized HS≤1+Cp_i, identity covariance O(p_i²) by canonical orthogonality also for adjoints and A0 inverse near I. Reverse nojump intervals are adjoints of forward nojump intervals, hence uniformly near ideal op on same global nojump-good event, including inverses; no new martingale needed.

Propagate C' backwards through fresh L previous reverse rows: reverse nojump block M=U† B, so similarity M^-1 X M = B^-1 U X U† B. This is fresh gate twirl FIRST, then deterministic local positive similarity. After first fresh matching gate twirl covariance of local C' diagonal, identity/traceless cross zero. Each next step's gate twirl follows previous similarity, so regroup as prior positive-similarity weighted heatbath (section 3 of actual-subchannel proof): similarity preserves local trace/identity, squared normalized HS on each unitary Weyl W is 1+O(p²) by trace linear cancellation; followed by exact 2-design twirl gives entrywise ideal heatbath domination. Across fresh stretch diagonal nonzero distribution after last gate twirl ≤(1+o)/(q−1)+ε. There is a FINAL row similarity after this last twirl: it preserves global identity and traceless subspaces, has operator-space norm and inverse ≤exp(C n p_max)=1+o. Thus its action on covariance bounded Loewner by (1+o) times uniform traceless projection, with identity weight e_i unchanged, even if covariance no longer diagonal. Mean Choi sample under prior near-ideal nonunitary frame therefore same complete upper (1+o)I/q+C p_i² R using full Weyl twirl on reference, as forward proof. For partial matching, initial local C' may be on site idle in earliest reversed gate, but within b reverse rows its site active; before first active gate all other local similarities act identity away from support, so initial diagonalization delayed at most b, then same, choose L larger. Full matching simpler here.

Weighted sample residue stopping on previous reverse nojump frame, current fresh interval deterministic norm bound exp(C n L pmax)≈1, discard first L reverse sample rows scalar cap, same actual bin cap. Posterior row weights reversed, unchanged scalar classes/gains. Thus for arbitrary independent incoming PSD Choi J of CP map with effect≤1+o and cap R, actual favorable rare pattern adjoint composition gives

    cap_out ≤ (1+o)/q + (1+o) R exp(−G_P),

where G_P=sum strong class gains, on gate success. If zero strong bins, use near-unital cap factor1+o instead of artificial baseline; zero-fault rare pattern is single near-unitary nojump map in either orientation. All exact CP maps, effect/output nearI as before. Forward and reverse cap recursion uniform incoming bound and pattern. Choi cap invariant under adjoint (swap+complex conjugation of vectorized Kraus), so reverse cap gain translates to precomposition of a CP channel by rare-first array. No claim diamond norm invariant under adjoint; we use exact CP suborder and both effect/output.

## 4. Clean spanning spacer moment lemma

For any independent CP maps A,B on system dimension D=d^n with normalized Choi, insert independent ideal local exact-design circuit U of L=C_b n clean layers. On normalized Hilbert–Schmidt operator space dim q, write superoperator A,B, adjoints HS. Frobenius²=q Tr J_A². Local gate conjugation representation twirl on operator-space matrices kills offdiagonal product-Weyl label entries whenever pair labels differ, replaces equal nonzero pair labels by uniform nonzero sector, identity separate. After ≤b covering rows every offdiagonal basis entry is killed (an offdiag pair-index difference survives other twirls only on complement until a differing site covered; diagonal never creates offdiag). Then diagonal heatbath constant gap from prior. Thus for arbitrary operator-space matrix T,

    ||E[Ad_U† T Ad_U]−(α P_0+β P_perp)||_F
        ≤ e^(-C n)||T||_F,

where P_0 projection to normalized identity, α=<I,T I>, β=(Tr T−α)/(q−1), choose L constant multiple n large enough for any fixed C. Reverse order if needed same. First moment E Ad_U is EXACT global depolarization: each local pair Haar first twirl equals product of local site depolarizers, commuting, and every site covered in b rows. These statements include arbitrary entangled operator-space matrices, no assumption global full Haar beyond two moments.

For fixed A,B, set T=B†_HS B, α_B=||B(I)||_(2,τ)^2, β_B=(q Tr J_B²−α_B)/(q−1). Then

    E_U Tr J_(B Ad_U A)^2
       ≤ [α_B ||A†(I)||_(2,τ)^2]/q
           + [q/(q−1)] Tr J_B² Tr J_A² + err.

Indeed Tr purity=(1/q)||B Ad_U A||_F²; identity sector ||P_0 A||_F²=||A†(I)||², discard nonnegative subtraction in β term. Error≤q^-1 ||AA†||_F ||T−twirl||_F ≤q^-1 e^-Cn ||A||_F²||B||_F². When CP A,B trace effects≤constant, Tr J≤constant, purity≤constant², Frobenius²≤C q, so |err|≤C q e^-Cn, choose C large so q-scaled err exp(-Ωn). Conditional A,B random independent stage gates, average afterward. Also exact first moment gives

    E_U Tr J_(B Ad_U A) = Tr J_A · Tr J_B

for any CP A,B, by depolarizing A(τ) on system. Thus trace mass multiplies in expectation across independent spacers/stages. These are simple exact second/first moment identities, not higher-design assumptions.

### Installing spacers without changing profile

Between every adjacent ordinary/ultraweak stage (after grouping consecutive rare arrays), allocate L=C_b n clean ideal layers by taking from an adjacent ordinary block's boundary, possible since all ordinary t≫n and finitely many boundaries. Remove residual local nonunitary noise on those rows (absorb deterministic polar carriers into next ideal gates as normal). Total diamond perturbation ≤C n L p_j=O(n² p_j)=o(1) since β_j>2. Gate laws remain independent exact designs under deterministic carriers, coverage schedule unchanged. Removed ordinary entropy coefficient negligible: L p_j a_j→0. Thus prove profile for modified circuit with ideal independent spacers; original complete distances differ o(1) by diamond triangle (restart also output comparator). No assertion CP-subchannel of unmodified circuit via this perturbation.

## 5. Interior composition purity and bicomplete smooth cap

Consider modified middle from first ordinary block through last ordinary block, with internal ultraweak arrays. Reserve input noisy prefix Π from FIRST ordinary and output noisy suffix Σ from LAST ordinary, each o(t) from section 2, independent middle and exterior gates; if same ordinary block both fit. Remaining interior ordinary entropy coefficients c_j unchanged. For every fixed favorable coarse pattern vector of INTERNAL ultraweak arrays, normalized conditional CP map Λ_P of interior (ordinary stages actual CPTP, rare arrays actual normalized pattern maps, ideal spacers). With prob1−o uniformly patterns its effect and output on I both I+o in op: ordinary TP and forward near-unital op section 2, rare actual favorable patterns effect/output nearI in op (per-bin cb∞/diamond and concentration as actual subchannel proof), finite composition. Expected normalized Choi trace ≤1+superpoly small even on failures: ordinary effect1 exactly, rare effect failures superexp dominate deterministic exp(poly) norms. We need a CP subchannel with controlled purity before clipping.

For each interior ordinary stage keep actual typical/regular CP G_j≤Φ_j (canonical location counts lower c_j−η, upper c_j+η for a fixed small η>0; choose η<c_j). Prior unscaled noncentered bound (see mixed ordered note section 2) yields

    E Tr J_Gj≥1−exp(−Ω(n/a_j)),
    E Tr J_Gj²≤(1+O(S_j p_j))/q + exp[−(c_j−η)n+o(n)], S_j=n/a_j.

The uniform baseline factor 1+O(S_jp_j) and singleton terms are actually polynomial-or-exponentially small by previous explicit overlap estimates; above saturation not used to derive this inequality. Absorb o(n) into another η n, defining ordinary gain A_j=(c_j−2η)n>0. Also G_j effect≤I deterministic, and E||G_j(I)||_(2,τ)^2≤E||Φ_j(I)||²≤1+O(S_j p_j) by positive order and standalone HS output lemma (section 1 of mixed ordered note). This is polynomial small error for β_j>2.

For each interior favorable ultraweak pattern P_j, keep normalized actual pattern CP map Ψ_Pj on its local nojump/effect/output/cap good event, set to ZERO on failure (CP submap of conditional stage). Denote G_j; gate event depends only that stage gates, not spacers or incoming. Its deterministic effects/output nearI upper on success, 0 on failure, normalized Choi trace expectation≥1−poly-small uniformly (effect/output failures superexp, cap failure exp−Ωn). Actual Choi cap from dressed proof≤(1+O(1/n))/q+(1+o)e^-G_Pj (all h0 superpoly, cap δ=1/n). Hence purity ≤(1+O(1/n))/q+(1+o)e^-G_Pj. If pattern has positive count, favorable broad posterior implies every finite non-tail selected class r_bound≤e·actual max posterior≤e e^-a/2, so gain per occupied bin≥a/2−O(lnn)≫ln n; tail class has lower≥3lnq minus surprise o(n), also large. Thus positive-count rare stage gain≫ln n, purity residual superpoly small. If zero count, map is exact single near-unitary normalized nojump on success, zero on failure; handle it as purity multiplicative1+superpoly, no additive baseline.

Compose all G_j through independent ideal spacers, giving CP G≤Λ_P. Using spacer lemma iteratively and independence yields, for fixed finite number stages and uniform favorable patterns,

    E Tr J_G≥1−n^-c;
    E Tr J_G²≤(1+n^-c)/q + C exp(−H_mid),

where c>0 fixed (may shrink) and H_mid=sum A_j of ordinary interior stages + sum G_Pj gains of rare interior patterns. To see purity induction: at first positive ordinary stage direct bound; each subsequent positive stage maps incoming purity P to ≤(1+poly-small)/q+(1+O(q^-1))P·P_stage+exp(-Cn), with effect identity factor≤1+superpoly or deterministic1, output identity mean from above. Expand products (1+o)/q + residuals; cross terms involving one q^-1 times any positive-stage residual are q^-1 times superpoly small or exponential because ordinary A_j=Ωn and rare positive gain≫lnn. Finite baseline stays (1+n^-c)/q, main residual exp(-sum gains) times bounded constants. Zero-count rare maps preserve purity up to1+superpoly by direct HS operator norm, and intervening ideal spacers unitary. Trace expectation exact product via first moment; each individual trace≥1−poly small. All effects of composed G ≤constant deterministic, so spacer error bound valid. Independence of stage-local clipping failures and spacer gates exact. The constant c can be taken e.g. any sufficiently small positive <1 and < min_j(β_j−1)/2.

Fix η>0 as above and an additional entropy slack δ>0. If H_mid≥ln q+δ n, then q E purity≤1+n^-c+e^-δn, E trace≥1−n^-c, Cauchy–Schwarz gives E||J_G−I/q||_1≤n^-c' for c'>0. Clip J_G at r=1/q; discarded trace≤this. If H_mid<ln q+δn, clip instead at

    r=exp[−min(H_mid,lnq)+δ n].

Expected discarded trace≤E purity/r≤C e^-δn. In both cases omitted actual tail T=Λ_P−G_clip CP, normalized expected Choi trace≤n^-c' because E Tr J_Λ≤1+superpoly and G trace≥1−poly. On high-prob gate event actual Λ_P effect/output op≤2, hence T†I,T(I) cap≤2; normalized traces both Tr J_T≤n^-c'' w.h.p by Markov. Independent reserved Π and Σ. Section2 actual backward witness smoothing gives ||Π† T†I||∞→0; forward Σ smoothing gives ||Σ T(I)||∞→0. Also Π(I)≈I by forward drift, so

    R=Σ T Π has effect R†I=Π† T†I→0 (Σ TP),
    R(I)=Σ T Π(I)≤(1+o) Σ T(I)→0.

Thus actual conditional middle channel ΣΛ_PΠ has CP SUBCHANNEL C_mid=Σ G_clip Π with both tail diamond and adjoint diamond o. Its effect and output nearI because actual conditional middle both nearI and removed tails small. Choi cap≤(1+o)r: precompose Π TP gives unital transpose reference map preserving cap, postcompose Σ has Σ(I)≈I. This is bicomplete CP smoothing of accumulated interior entropy, uniform fixed favorable pattern. All cap/failure estimates in probability uniform; no gate dependence of selected scalar pattern.

## 6. Complete upper for arbitrary rare exterior arrays and high total info

Let rare-before and rare-after arrays (possibly absent) use their favorable coarse patterns with gains G_pre,G_post. Internal gains in H_mid as above. For fixed total favorable pattern vector with effective total

    H_mid+G_pre+G_post ≥ ln q+3δ n,

construct C_mid as section5. If H_mid≥lnq+δn, cap already (1+o)/q; composing any exterior normalized rare pattern with nearunital output (forward) or nearTP effect (precompose) preserves near cap; both effects/output nearI. Otherwise cap exponent min(H_mid,lnq)−δn. Apply section3 REVERSE dressed actual rare-before cap recursion to C_mid† (incoming CP Choi cap same, reference bound from C_mid output nearI). This gives cap ≤(1+o)/q+(1+o)r e^-G_pre of actual CP composition Ψ_pre† C_mid†. Take adjoint, giving cap same for C_mid Ψ_pre, still actual CP subchannel of forward conditional physical full through middle. Effects/output nearI. Then apply forward dressed rare-after cap recursion, cap≤(1+o)/q+(1+o)r e^{-(G_pre+G_post)} (zero-count arrays nearunitary factor1+o). Since H_mid<lnq+δn,

    min(H_mid,lnq)−δn+G_pre+G_post
          ≥ H_mid+G_pre+G_post−2δn ≥lnq+δn.

Thus final actual kept CP subchannel has J cap≤(1+o)/q, effect/output nearI. Its CP tail relative to actual normalized conditional full map has effect o because both maps effects nearI; all inclusions exact in modified spacer circuit. Choi CP domination by (1+o)Rτ and nearTP effect yield full diamond distance of kept map to Rτ→0, then actual normalized conditional channel also. Uniform in high pattern vector (finite stages, uniform gains/effects); on failure effect-good norm bounded, on rare effect failures superexp dominate deterministic large norm, so expected half diamond→0. No assumption diamond invariant under adjoint.

Choose η,δ small fixed; ordinary lower gains sum c_ord n−2sη n. Total rare coarse gains approximate their full scalar information from below up to o(n) on favorable pattern surprises/counts, unless tail class chosen (one gain≥3lnq−o(n) itself enough). Indeed each array's full/grouped binary info transfer o_p(n), finite widths and pattern surprises≤o(n) with high prob by count patterns poly^K and K ln n=o(n); choose deterministic o(n) bound. Therefore all but o(1) of physical histories with I_rare/n>2 ln d−c_ord+2sη+4δ belong to above high pattern vector condition. Actual full modified channel TP, high CP sum approximates mass times Rτ, remainder CP effect gives upper limsup E δτ≤Pr[Y≤2 ln d−c_ord+2sη+4δ]. Let η,δ↓0, boundary atom excluded. Restore original spacer noise via diamond o.

## 7. Arbitrary-comparator lower and restart

Select ordinary low-count CP subchannels in each full modified ordinary block (including reserved prefix/suffix; those remain part of ordinary physical stage). Rank≤exp[(c_j+η)n+o(n)], expected normalized Choi trace→1 from scalar count tail, effect≤I. Rare joint favorable coarse patterns containing total binary info I_rare,Bern≤(2 ln d−c_ord−slack)n: no selected tail class because its single conditional info exceeds threshold, and information within joint pattern varies by≤K_n=o(n). Full/grouped info difference o_p(n), finite pattern union. All retained joint rare history probabilities≥exp[-(2 ln d−c_ord−slack)n−O(K_n)], number≤exp[(2 ln d−c_ord−slack)n+o(n)], Kraus marks factor exp(O(K_n))=exp(o(n)). Compose any such rare CP history with ordinary low CP histories through ideal spacers; Choi support rank of union≤product of path counts/ranks ≤q exp[-(slack−sη)n+o(n)], choose η small.

Actual Choi mass on this support includes these low conditional paths with positive coefficients. For any fixed low rare pattern vector, expected normalized Choi trace of composition of ordinary G_low and rare normalized pattern maps (spacers independent) tends1: spacer first moment exact global depol gives product of individual expected traces. Rare nearTP effects uniform, ordinary low effect≤I; on rare effect-good events total composite trace≤1+o, and superexp failures dominate deterministic exp(poly) norm. Thus expected positive trace excess above1 is o, combined with expected trace≥1−o gives expected deficit o. Weighted rare pattern scalar averaging and Markov yield actual support mass≥Pr[I_rare/n≤2 ln d−c_ord−slack']−o_p (adjust fixed slack for grouping/info transfer). Actual output marginal deterministic cap exp(O(Σ ordinary n/a_j+μ_rare)) τ=exp(o(n))τ, since rare μ=O(K_n+1), fixed #stages. Arbitrary σ high-eigenvalue trim with exponential support deficit as prior gives Bell-input uniform min lower; send slack,η↓0. Original spacer perturbation diamond o.

Actual output on τ close τ by standalone HS squared-impurity lemma for whole circuit: Σ ordinary p²=Σ O((n/a_j)p_j)→0 and rare Σp²≤pmax μ→0. Thus δ_restart−δτ→0 in prob, all three same nonresonant spectrum.

## 8. Scope and partial matching extension

Proof above stated full matching for simplest site timing. The same argument should extend exactly to arbitrary constant-coverage partial matching with after-active idle grouping separately in each stage; remove O(nb) boundary idle noise slots at stage boundaries (residual diamond O(npmax)=o), absorb carriers, grouped impurities y=sum physical p+O(square) and total squared rates ≤b Σp². Prior weighted ordinary collision and arbitrary idle-site spectrum notes already handle such grouped arrays, and forward drift/sample comparison rates uniform up to constants. Clean spacer coverage unchanged and reverse dressed lemma addresses initial idle site at most b delay. For conservative initial statement keep full matching until this grouping extension independently audited.

Finite-stage restriction essential in present proof (uniform positive ordinary entropy coefficients, fixed β>2, finite spacer/trace products); no growing arbitrary number of ordinary intervals, no β≤2, no polynomial resonance. Historical priority unconfirmed. Standard Watrous/Choi CP order, BHH local moments, Gour arXiv:2609.15004 (ordinary smoothing vs actual CP suborder distinction), prior Dalzell/Mele scopes credited. AI-assisted research.


### Self-audit clarifications

Exterior boundary clean spacers (between rare-before and first ordinary, or last ordinary and rare-after) are implicit unitary factors in section 6. They may be absorbed into input/output units of C_mid (or inserted explicitly before reverse/forward rare cap recursion), preserving Choi cap and conjugating near-identity effects/output, with gates independent of exterior rare arrays. Internal spacers only are used in interior purity multiplication. Lower trace products include every spacer.

For reverse dressed rare covariance, the last positive similarity S_B after final fresh gate twirl is block diagonal in global normalized identity ⊕ traceless operator space because it fixes identity and preserves trace. Thus if diagonal covariance ρ≤e_i P_0+w P_perp, then S_B ρ S_B*≤e_i P_0+w ||S_B||² P_perp; no cross block or identity leakage, and ||S_B||≤exp(C n p_max)=1+o. Earlier weighted heatbath transitions include each prior similarity immediately before the following gate twirl. This is the only difference in gate-before/noise-before orientation.

Ordinary G_j purity bound below entropy uses unscaled main term exp[−(c_j−η)n+o(n)], while baseline errors retain explicit O(S_j p_j) and singleton exp−Ωn factors, so polynomial precision of q-scaled uniform baseline in composition is not inferred from a bare o(1). Rare positive-pattern cap baseline likewise O(1/n)+superpoly small via δ=1/n, and positive gain≫ln n by favorable posterior spread (for finite classes r_bound≤e·actual posterior max, tail classes one macroscopic gain). Zero-count rare stages never add another q^-1 baseline, handled by nearunitary HS contraction. These distinctions ensure polynomially small trace witness for clipping tails.

