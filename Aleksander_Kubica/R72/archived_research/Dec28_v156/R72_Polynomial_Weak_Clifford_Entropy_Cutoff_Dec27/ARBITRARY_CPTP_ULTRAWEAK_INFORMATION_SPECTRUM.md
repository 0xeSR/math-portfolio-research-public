# Arbitrary nonunital local CPTP information-spectrum law in the ultraweak regime

December 28, 2026. Candidate extending the complete exact-design Pauli information-spectrum theorem to genuinely arbitrary local nonunitary CPTP noise. It uses algebraic canonical Kraus-category weights only, never assumes their actual physical probabilities independent of input. Uniform all-interval normalized nojump concentration and input/output effect normalization of broad one-jump mixtures control conditional CP patterns in diamond. Choi operator-cap recursion with a small identity-jump covariance term then proves actual complete upper. Exact lower uses heavy coarse patterns, Choi support rank and deterministic output cap. This is a substantive candidate awaiting independent audit.

## 1. Statement

Fix local dimension d≥2, connected graph of n sites with deterministic partial-matching schedule, every edge used in every b consecutive layers for fixed b; independent active pair gates with arbitrary exact unitary 2-design laws. Every site, idle or active, receives arbitrary deterministic local CPTP N_ℓ after each physical layer. Let normalized local Choi eigenvalues λ_(ℓ,0)≥λ_(ℓ,1)≥…, p_ℓ=1−λ_(ℓ,0), p_max=max p_ℓ, μ=Σ p_ℓ, and assume

    a=ln(1/p_max),       a/ln n→∞,
    μ≤n^A for some fixed finite A.

Pure unitary p_max=0 case trivial. Physical depth arbitrary finite deterministic, rates may vary arbitrarily many scales, including zeros. Define independent formal classical eigenvalue draws Z_ℓ with law λ_(ℓ,j), and total supplied information

    I_full = Σ_ℓ [−ln λ_(ℓ,Z_ℓ)],
    K = #{ℓ:Z_ℓ≠0}.

These are mathematical scalar variables from local Choi spectra, NOT asserted physical Kraus event probabilities on an input. Let K_n deterministic with Pr[K>K_n]→0 and margin m_n satisfying

    m_n→∞,    (K_n+1) ln n=o(m_n),    m_n≤2n ln d.

Let q=d^(2n), τ maximally mixed. For actual full random CPTP circuit, the complete half diamond distances to optimal replacement, actual restart, and τ satisfy

    δ_min ≥ Pr[I_full≤ln q−m_n]−o_p(1),
    E δ_τ ≤ Pr[I_full<ln q+m_n]+o(1),
    ||Φ(τ)−τ||_1→0 in probability.

Consequently if Pr[|I_full−ln q|≤m_n]→0, all three distances equal Pr[I_full<ln q]+o_p(1). This includes arbitrary multi-scale hybrid Gaussian/compound-Poisson ultraweak spectra when K_n ln n is below their fluctuation scale. No fixed or ordinary polynomial noise spectrum claim. Stronger-noise exact entropy one-scale theorem is separate.

Proof first treats full matching, in fact any after-active grouped representation whose nontrivial noise factors all sit at active pair sites. Section 9 restores arbitrary idle sites and physical eigenvalue information.

## 2. Canonical residual maps and scalar algebraic path expansion

Remove local dominant polar carriers exactly as prior: normalized Choi spectral Kraus K_i, dominant K0 has normalized HS norm squared 1−p, after polar carrier K0=√(I−Q), τ_local Q=p, ||Q||≤d p; other Kraus Hilbert–Schmidt orthogonal to K0. Deterministic carrier unitary absorbed into next active gate on site, or final product unitary. Exact design law preserved under deterministic local multiplication. Residual channel N=Id+O_d(p) in local diamond, sends I≤(1+C p)I.

Define normalized nojump A0=K0/√(1−p), CP map N0=Ad_(A0), and normalized jump CP map Jmp=Σ_(i>0) Ad_(A_i), A_i=K_i/√p. At p=0 residual identity and zero scalar jump term (arbitrary notation for its unused jump CP). Then

    N=(1−p) N0+p Jmp

exact CP sum. Neither normalized category assumed TP. τ_local(A0²)=1, ||A0−I||≤C p; c0=τ_local A0=1+O(p²), c0>0 because variance τ_local(A0−c0 I)^2=1−c0²=O(p²). Jump maps satisfy τ_local Jmp(I)=1, τ_local Jmp†(I)=1, both effects/output PSD ≤d I, hence local diamond≤d. Identity component of normalized jump Kraus covariance is

    e_loc=Σ_(i>0)|τ_local A_i|²
         = Σ |τ_local((I−A0†) A_i)|² ≤ C p² Σ τ_local A_i†A_i = C p²,

by exact canonical orthogonality τ_local A0† A_i=0 and HS Cauchy–Schwarz.

Expanding all local CP sums gives actual channel Φ=Σ_H w(H) Ψ_H, where H is binary category location set, w(H)=Π_{i∈H} p_i Π_{i∉H}(1−p_i) scalar independent Bernoulli weights (sum1), and Ψ_H normalized CP history channel (NOT necessarily TP). Any coarse physical category pattern yields corresponding CP subchannel w(P) Ψ_P, normalized Ψ_P mixture by conditional scalar weights. CP positivity of remainder is exact regardless of actual input-dependent instrument probabilities. Define I_B=−ln w(H). Full eigenvalue information differs by nonnegative conditional mark surprisal with expected value≤μ ln(d²−1), so o_p(m_n) because μ=O(K_n+1)=o(m_n). The bound μ=O(K_n+1) follows from independent Bernoulli Chernoff: if μ→∞ and K_n<μ/2 along subsequence, P[K≤K_n]→0 contradiction; bounded μ trivial. Thus working with Bernoulli information at margin m_n/2 suffices to obtain theorem for I_full. We use m for this working margin below.

## 3. Uniform ALL normalized nojump segments near ideal, no depth factor

In after-active residual representation, all nontrivial noise factors occur just after active pair gates on their sites. Pull ideal circuit into common input frame. At each active pair slot e in row j, normalized nojump local tensor A0,u⊗A0,v, with identity used at any zero rate, is conjugated by ideal prefix U_j. Because other gates in same matching disjoint, this common-frame pair factor depends only on earlier full ideal frame and fresh pair gate, not unrevealed same-row gates. Divide by scalar c0,u c0,v to obtain B_e with conditional mean I by exact first moment of fresh pair gate, ||B_e−I||≤C(p_u+p_v). Each pair factor chronologically multiplied on left; disjoint within-row factors commute in common frame, order arbitrary. Product P_s=B_s…B_1 is matrix martingale (P_0=I), since conditional E B_s=I. This is nojump product, not actual noisy path.

Let h=e^(-a/16) (constants adjusted if grouped p_max≤C original). Stop product martingale at first ||P_s−I||>h. Before stopping ||P||≤2, so Hermitian dilation increment of (B_s−I)P_(s−1) conditional mean0 and norm ≤C(p_u+p_v), deterministic bound; after stop zero. Hermitian dilation linear, top eigenvalue equals op norm of underlying matrix difference. Conditional scalar Hoeffding via functional calculus for meanzero Hermitian Z, ||Z||≤c, gives E e^(θZ)≤cosh(θc)I≤e^(θ²c²/2)I. Golden–Thompson iteration and spectral Markov on stopped final martingale yield

    Pr[sup_s ||P_s−I||>h] ≤ 2D exp[−h²/(C Σ_i p_i²)]
                          ≤2D exp[−h²/(C p_max μ)], D=d^n.

No union over depth or intervals: stopping retains first exceed value. If all p zero exact. Since a≫ln n and μ poly, exponent e^(7a/8)/poly exceeds every fixed power of n; failure superexponentially small compared with exp(−n^C) for any fixed C. On success every subinterval normalized B product P_b P_a^-1 differs from I by O(h), since all P close I and invertible. Scalar products c0 over any subinterval differ from1 by O(Σ p²)=O(p_max μ)=o(h), so actual normalized A0-factor segment product also O(h)-close identity in op. This includes subintervals ending/starting inside a matching row. Changing common input frame to any bin's local input frame is unitary conjugation, preserves closeness.

For any consecutive bin with zero category jumps, its normalized history CP map differs from ideal unitary channel by O(h) diamond, uniformly every bin, because ||Ad_A−Ad_I||_diamond≤||A−I||(||A||+1). For bin with exactly one category jump at arbitrary allowed location, compare normalized history map to ideal-bin unitary after only the normalized local Jmp conjugated by ideal prefix to bin start. Two nojump segments near identity and at most one partner site's omitted A0 (O(p_max), commuting with its jump partner before and after local conjugation) yield O(h) diamond error, uniformly all locations. Normalized jump diamond norm≤d, so fixed constant per bin. All other row factors can be included in segments by arbitrary order of commuting disjoint pair factors. This uniform op event avoids a d^K amplification over histories.

## 4. Polynomial coarse patterns with broad one-jump conditional locations

Set ε=n^(-A'-2) for fixed A' large enough bounding total grouped μ≤n^A'. Since p_max superpolynomially small, every row mass≤n C p_max≤ε/2 eventually. Deterministically partition physical rows greedily into consecutive bins with sum p≤ε; completed nonfinal nonempty bins mass≥ε/2, number B≤2μ/ε+1=poly(n). Multi-hit scalar probability any bin ≥2 ≤Σ μ_bin²/2≤ε μ/2=o(1). Final bin occupancy probability≤ε; discard final occupied bin as bad pattern (if final empty retained). No depth bound.

Condition on 0/1 occupancy each bin. In occupied bin, normalized scalar location law π_i=[p_i/(1−p_i)]/Z_bin, Z_bin=Σ odds. Nonfinal bins Z_bin≥ε/2, so max raw π_i≤C p_max/ε. Condition each occupied bin further on selected width-1 raw location surprisal class j_i=−ln π_i: classes [r,r+1), integer r=0,…,H−1, tail r=H with H=ceil(3 ln q), class conditional mass w_r, max posterior probability≤e^-r/w_r. All such choices deterministic from scalar CP expansion, not measurement. Number classes O(n). Coarse pattern P records occupied bins and classes; w(P) exact scalar mass, Ψ_P exact composition of independent-bin normalized CP mixtures (because algebraic location weights factor). In any no-hit bin Ψ_B normalized nojump; in occupied bin one-jump mixture with nojump at all other locations. Compare to approximate bin map Φ_B^0 obtained by dropping all normalized nojump filters, retaining ideal gates and normalized Jmp at weighted posterior locations. Empty Φ_B^0 ideal unitary.

In addition to no multi-hit, no final occupied, and total count≤K_n, require each occupied class's ACTUAL max posterior probability ≤r0=e^(-a/2), superpolynomially small. If class violates, its mass w_r≤(max raw π)/r0≤C e^(-a/2)/ε. Union scalar probability of selecting any such class ≤B·O(n)·C e^(-a/2)/ε=o(1) (occupancy factors ≤1). Thus broad posterior classes have total favorable scalar mass1−o(1). Important: this uses actual class posterior max, not just possibly loose lower width bound for tail class.

Among patterns with ≤K_n occupied bins number≤(K_n+1)(B O(n))^K_n, log=O((K_n+1)ln n)=o(m). Exclude patterns whose own surprisal S_P=−ln w(P)>m/8: scalar probability ≤#patterns e^-m/8=o(1). Call remaining patterns favorable. Total favorable scalar mass1−o(1). For every history in P,

    I_B(H)=S_P+Σ_occupied [j_i+ln w_(r_i)],

exact conditional location information, and −ln w_(r_i)≤S_P. No input dependence asserted.

## 5. Approximate TP/unitality of each broad normalized jump bin and actual pattern

Fix a favorable occupied-bin posterior location law. Let ω_j be its physical row total, so ω_max≤n r0. In bin input frame its approximate normalized jump mixture Φ_B^0 before final ideal-bin unitary has effect on identity equal weighted average of

    U_j† Jmp_i†(I) U_j,

and output on identity similarly weighted U_j† Jmp_i(I) U_j. Both local operators normalized trace1, PSD cap d. Each eligible location at active pair just after fresh gate; conditional on all prior bin rows, exact first moment of its fresh pair sends local operator (tensor partner identity) to I, then fixed earlier frame still I. Within-row convex average preserves exact conditional mean I. (Rows zero posterior weight no effect.) The effect/output are therefore sums over rows of weighted conditional-mean-I Hermitian matrices. Their centered martingale increments norm≤Cω_j, total squared bound≤CΣ ω_j²≤C ω_max. Matrix Hoeffding (as above) two-sided gives, for both K=effect and output,

    Pr[||K−I||>h] ≤ C D exp[−h²/(C ω_max)].

With h=e^-a/16, ωmax≤n e^-a/2, exponent e^(3a/8)/poly superpolynomial beyond any fixed power. Final ideal unitary only conjugates output, effect unchanged. Uniform for each favorable pattern, union occupied bins poly negligible superexponential. Empty approximate bins exact unitary. Hence approximate composition Φ_P^0 has effect and output bounded Loewner between (1−h)^B I and (1+h)^B I by positivity, so both I+o(1). Likewise every partial composition. Its diamond norm≤(1+h)^B≈1 (CP norm identity effect).

On joint effect/output good and global nojump event section 3, exact normalized physical pattern Ψ_P differs from Φ_P^0 by O(B h) diamond: each bin maps differ O(h), approximate bin CP norms≤1+h, exact bin norms≤1+O(h) by triangle, telescope product without exponential-in-K cost. Thus Ψ_P also has effect I+o(1) and sends τ within o(1) trace of τ, uniformly favorable patterns. On failure, deterministic normalized map norms ≤exp[C(K_n+μ)] (each jump norm≤d, normalized nojump norm≤1+C p), similarly approximate; superexponential failure bounds dominate this polynomial-exponent norm since μ poly, K_n≤O(n). Consequently these diamond/identity/output approximations hold uniformly in EXPECTATION over gates for each favorable pattern as well. No union over all patterns required.

In particular if scalar favorable total mass s=1−o(1), actual CP sum Φ_fav=Σ_fav w(P) Ψ_P has effect s I+o in expected op and output Φ_fav(τ)=sτ+o expected trace. Actual remainder Φ−Φ_fav CP with effect I−Φ_fav†(I), norm≤1−s+o expectation, hence remainder diamond o(1). This yields actual ||Φ(τ)−τ||_1→0 in expectation/probability, proving restart versus τ equivalence. This CP remainder control is why scalar pattern probabilities need not be physical all-input probabilities.

## 6. Choi operator-cap recursion for broad normalized Jmp mixtures

Fix favorable pattern, process approximate Φ_P^0 bins in physical order. Incoming normalized Choi J of partial approximate CP composition PSD; on prior effect-good events, reference marginal Tr_A J=(effect)^T/D≤(1+h)^B τ_R. Its op cap R given by preceding recursion. Condition prior bin gates so J fixed independent current bin gates. Unlike Pauli case J need not TP exactly, but reference upper suffices.

For one occupied bin, sample normalized local Jmp_i conjugated by ideal prefix U_j, acting on output half of J. Each PSD sample cap d R because local Jmp_i(I)≤d I. For fresh gap ≥L=C_b n, conditional second-moment covariance of normalized jump Kraus vector becomes diagonal in global Weyl basis: at first reversed active pair twirl containing jump site, identity/traceless cross terms vanish, diagonal uniform within pair traceless sector; subsequent pair twirls preserve diagonality. Exact local 2-design and previous edge-coverage gap mix nonzero labels to uniform with entrywise ε_n≤e^(-3n ln(d²)), while identity weight e_i≤C p_i² preserved exactly by conjugation. Thus conditional sample mean Loewner

    E X_j ≤ C p_i² R I
              + [1/(q−1)+ε_n] Σ_(all Weyl labels) (fixed-frame Weyl⊗I) J (...)†
          ≤ C p_i² R I + [(1+h)^B (q/(q−1)+qε_n)] I/q.

Full Weyl twirl gives τ_A⊗Tr_A J≤(1+h)^B I/q, explicit reference complete. For within-row/location mixture same bound with maximum relevant p_i. In selected class r (lower surprisal), mass w_r, let r_bound=e^-r/w_r (may be loose for tail). Since p_i/(1−p_i)=Z_bin π_i and Z_bin≤C ε≤C, all eligible p_i≤C π_i≤C π_i/w_r≤C r_bound. Identity mean term ≤C r_bound² R. Row ω_max≤n r_bound. Weighted matrix Chernoff lemma from exact-design op-cap proof applies unchanged with sample cap dR, mean cap μ_op=A_ref/q+C r_bound² R, at δ=1/n:

    R_new ≤ (1+1/n)A_ref/q + C' R (r_bound²+n^4 r_bound),

failure exp(−Ωn), conditional all prior gates. Here A_ref=(1+h)^B(q/(q−1)+qε_n)=1+o(1). For strong classes define gain g_i=max(0,r_i+ln w_(r_i)−C_1 ln n), fixed C_1 large (e.g. 10); g_i>0 implies r_bound≤n^-C1, so r_bound²≤r_bound and coefficient b_i≤n^-2 e^-g_i. Weak occupied bins use approximate unital cap growth ≤1+h on effect/output good (empty unitary). Rescale cap recursion by (1+h)^#bins to absorb all weak-bin growth. Then on cap and effect successes

    ||J_final||∞ ≤ (1+h)^B [A_n/(q(1−n^-2)) + exp(−Σ g_i)]
                 ≤ (1+o(1))/q+(1+o(1)) exp(−Σ g_i),

union strong cap failure ≤K_n exp(-Ωn)=o(1). A_n→1. This is the same geometric baseline as Pauli, now controlling nonunitary jump covariance identity part and non-TP reference marginal without renormalizing by an input filter (which would spoil the large gain). Conditional cap failure on effect-good event still approximate map norm≤1+o, so expected half diamond trivial O(1); effect failure superexponential handles larger norm as prior.

For favorable history I_B≥ln q+m, no tail selected gives Σ(r_i+ln w)≥I_B−S_P−K_n≥ln q+7m/8−K_n; gains ≥ln q+m/2 for large since K_n ln n=o(m). Tail selected gives single gain≥3 ln q−S_P−C_1 ln n≥ln q+m/2 (m≤ln q). Thus every such high history belongs to deterministically high-gain favorable pattern; total scalar mass s_high≥Pr[I_B≥ln q+m]−o(1). For each high-gain pattern approximate J_final≤(1+ζ)I/q, ζ→0, and effect E_final=I+o by section 5. Choi criterion makes (1+ζ)Rτ−Φ_P^0 CP; adjoint effect (1+ζ)I−E_final PSD norm≤ζ+o. Its diamond norm equals that effect norm; triangle yields half diamond of Φ_P^0−Rτ→0, including arbitrary reference. Restoring normalized nojump segments Ψ_P diamond o by section 5. Uniform expected half diamond→0 for each high pattern, accounting failures.

Actual high CP subchannel Φ_high=Σ_high w(P) Ψ_P thus differs from s_high Rτ by o expected diamond. Actual remainder CP effect I−Φ_high†(I) has op≤1−s_high+o expectation. Triangle against (1−s_high)Rτ yields E δτ≤1−s_high+o≤Pr[I_B<ln q+m]+o. This is the full operational upper; no assumption that atypical physical Kraus categories are small in diamond. Only CP domination/effects of selected patterns used.

## 7. Heavy low-information lower with non-TP histories

Consider favorable patterns containing at least one history I_B≤ln q−m. Tail class cannot occur because its conditional info ≥3 ln q−S_P>ln q (all other conditional infos nonnegative). With finite width-1 classes, information varies by ≤K_n within pattern. Hence every binary history in such selected heavy patterns has I_B≤ln q−m+K_n; their total number≤q exp(−m+K_n) because each scalar probability≥q^-1 e^(m−K_n). Each normalized CP binary history has at most (d²−1)^K_n individual Kraus operators (nojump rank1, jump rank≤d²−1). Thus for fixed gates support span P of all these CP history Choi ranges has rank≤q exp[−m+C K_n]≤q e^(-3m/4) eventually. These patterns have scalar mass ≥Pr[I_B≤ln q−m]−o by favorable mass1−o. Actual Choi J mass on P≥Σ_heavy w(Pat) Tr J_(Ψ_Pat) (positive remainder); section 5 gives expected trace deficits (1−Tr J)_+→0 uniformly patterns, hence random total deficit o_p(1) by Markov. This is actual physical Choi mass near heavy scalar mass, without assuming each normalized history TP.

Actual output marginal deterministic cap Φ(τ)≤exp(C Σ p_i) τ=exp(O(μ))τ from local residual N(I)≤(1+Cp)I, carriers/gates unitary. μ=O(K_n+1)=o(m). For any comparator σ, Q projects onto its output eigenspace eigenvalues>e^(m/4)/D, rank≤D e^-m/4. Actual Choi marginal mass on Q⊗I≤exp(O(μ)−m/4)=o(1). Test effect P'=(I−Q⊗I)P(I−Q⊗I) retains actual mass Tr PJ−o(1) by gentle bound uniformly σ; comparator σ⊗τ mass ≤rank P e^(m/4)/q≤e^-m/2. Gives δ_min≥Pr[I_B≤ln q−m]−o_p(1). Uniform all comparators, nonunital output handled by deterministic cap. Together upper and output closeness, all three distances spectrum-tail asymptotic when margin-window probability→0.

## 8. Full eigenvalue information and margin transfer

For grouped or original local Choi spectra, Bernoulli category info I_B is coarsening I_full by recording dominant vs other. Exact difference is independent-mark conditional surprisal with expectation Σ p_i H(λ_(i,k)/p_i,k>0)≤μ ln(d²−1)=o(m_n). Thus ||I_full−I_B||=o_p(m_n). Run sections above at margin m=m_n/2 (all resolution conditions unchanged). This yields stated lower and upper at original margin m_n via scalar probability transfer, since discrepancy >m_n/2 probability→0. No need physical realization of classical eigenvalue draws. If spectrum anti-concentrated in m_n window, random lower and expectation upper imply convergence in probability: all distances bounded [0,1], lower deficit expectation o, Markov on positive excess. Restart difference controlled by half ||Φτ−τ||_1.

## 9. Arbitrary idle sites and heterogeneous physical rate grouping

For actual partial matching each site active at least once every b layers. Collect its intervening deterministic local channel compositions immediately AFTER previous active gate, because intervening gates/noise on other sites commute; each group contains at most b physical noise maps. Initial pre-first-active product Γ involves O(nb) slots, can remove up to product-unitary residual O(n p_max) diamond; absorb product unitary into first active gates. Grouped canonical impurities y_g=s_g+O(s_g²), s_g=sum physical p in group, fixed b (canonical polar expansion as previous notes), y_g≤C p_max, grouped μ≈original μ. Grouped residual noise only at active pair sites, exactly the proof's after-active representation. Final polar carriers product unitary harmless. Zero impurity groups unitary residual identity. Thus all nojump martingale/fresh jump effect/covariance conditions above apply to arbitrary partial matching. Removing initial Γ changes all distances by o(1), restart by triangle; actual physical output cap same.

Need transfer scalar information/count under grouping, not assert equality of spectra. Let independent physical Bernoulli indicators in each group OR to Z_g with rate bar y_g=1−Π(1−p_i)=s_g+O(s_g²); disjoint groups independent. Grouped canonical Bernoulli rate y_g differs by O(s_g²); couple independent grouped indicators Y_g and OR Z_g with mismatch probability≤Σ|y_g−bar y_g|≤C p_max μ=o(1). On successful coupling grouped count ≤physical count, so K_n tail still. For physical binary history F and OR Z, exact information difference I_phys,B−I_OR=−ln P(F|Z)≥0; expected conditional entropy of each group's subhistory ≤Pr[Z_g=1] ln(2^b−1), total O(μ)=o(m_n). Thus difference o_p(m_n), without approximating rare physical probabilities. For positive s_g, y_g and bar y_g both s_g(1+O(s_g)), so occupied log difference≤C s_g≤C p_max, nojump log difference≤C s_g². On successful coupling, total information difference OR versus grouped canonical ≤C p_max K +C p_max μ=o(1) w.h.p since count≤K_n poly. Zero s_g both zero. Omitted initial O(nb) physical slots' expected binary info ≤C n h(p_max)=O(n p_max a)=o(1) since a≫ln n, so negligible. Combine with full eigenmark info transfer section 8. Physical supplied I_full and grouped Bernoulli information differ o_p(m_n) on coupling. Apply grouped proof with m_n/2, probability transfer as above. Grouped row max superpolynomial still, μ bound poly. This proves exact stated partial-matching scope if all prior grouping expansions accepted.

## Scope and status

This candidate gives actual complete-reference information-spectrum law for arbitrary deterministic nonunital local CPTP ultraweak noise, arbitrary rates/scales and time support, not just stochastic unitary histories. Key assumptions p_max=n^-ω(1), total impurity poly, count logarithmic loss small relative margin, constant graph edge coverage and exact pair designs. It explicitly distinguishes algebraic scalar Choi spectral variables from input-dependent instrument outcomes. No historical priority, external review, formal verification, or stronger-noise claim. Standard spectral Kraus/polar, Pauli/Weyl twirl, matrix Hoeffding/Golden–Thompson, Choi CP order and prior graph gap credited; primary comparisons as preceding notes. AI-assisted research.


## Independent root written mathematical audit, 01:28 UTC — PASS at precisely stated ultraweak regime
- Canonical K0†K0=I−Q by TP, normalized trace Q=p; deterministic polar unitary carriers absorbed into subsequent active pair or final unitary. A0 positive with HS^2=1, c0=1+O(p²) and ||A0−I||=O(p); orthogonality of canonical Kraus gives normalized jump identity covariance O(p²). Scalar CP expansion exact without pretending categories TP or input-independent instruments.
- In common ideal input frame, successive normalized nojump B factors have E[B|past]=I from a fresh active pair exact1design; other gates in same layer disjoint and cancel in conjugation. Predictable left product is matrix martingale. Stop at first operator exceed, Hermitian dilation increments bounded by O(p_u+p_v), scalar conditional chord/cosh plus Golden–Thompson yields maximal bound on stopped terminal product without depth union. All intervals P_b P_a^-1 uniformly near identity; product of c0 normalizers has deviation O(∑p_i²). One-jump bin drops two normalized nojump segments and partner small factor at cost O(h) in diamond, local jump CP norm≤d. No exponential amplification when telescoping near-TP bins.
- Greedy polynomial bins, multi-hit probability, final tiny bin exclusion, raw odds max≤C pmax/ε, exclude rare classes with posterior atoms >e^-a/2 using total class mass; number classes O(n), pattern surprisal low via counting. Condition only deterministic scalar category mixtures, no gates/inputs. Heavy/light margin transfers conditional eigenmark entropy≤μ ln(d²−1)=o(m), since total Bernoulli count whp≤K forces μ=O(K+1).
- Broad one-jump approximate bin effect AND output on identity each are row-weighted averages of conjugated local positive trace-normalized effects. Fresh active pair exact1design makes conditional mean I each row; centered Hoeffding on row martingales gives failure exp[-superpoly n], strong enough even normalized CP history norm e^{O(K+μ)}. Effect/output near I, telescope actual normalized maps versus approximate, arbitrary CP remainder controlled by exact TP overall effect, not scalar omitted mass. Thus actual output tau proximity.
- Choi cap recursion: prior approximate effect upper gives reference marginal≤(1+h)^B tau, not false TP. Local jump sample cap dR. First reversed active pair eliminates local identity/traceless cross, nonzero covariance heatbath fresh gap yields Loewner mean≤Aref I/q+O(p_i²)R I. On selected class p_i≤C r_bound and row atom≤n r_bound. Strong bins use weighted matrix Chernoff; weak ones approximate unital cap≤1+h. Geometric baseline plus multiplied b_i≤n^-2 exp(-g_i). Good patterns cover high scalar information, including tail class, via bounded surprise and log losses. For each pattern separately gate failure uniform; averaging scalar weights no exponential union. CP domination plus approximate effect gives complete diamond, and actual high subchannel CP remainder paid by effect.
- Heavy pattern whole support: tail excluded, info varies ≤K; history count≤q exp(-m+K), rank factor (d²−1)^K, actual Choi mass from near-normalized traces. Deterministic output cap e^{O(μ)}tau even without unitality; μ=o(m), so heavy comparator trimming uniform over all σ valid. Grouping partial matchings uses earlier independently audited y=s+O(s²) for at most b deterministic physical maps after carrier removal. OR coupling mismatch≤C pmax μ, exact conditional subhistory info expectation O(μ), occupied log-rate differences O(pmax) and unoccupied O(pmax μ), initial O(nb) event info negligible. No missing forced input TP assumption. Root internal proof PASS; arbitrary local CPTP, fixed d, constant edge schedule, pmax=n^-ω(1), total μ polynomial and K ln n=o(m). Does NOT cover ordinary polynomial weak-noise multiscale critical windows, graph coverage growing, fixed noise or non-design gates. No historical priority or external/formal verification.
