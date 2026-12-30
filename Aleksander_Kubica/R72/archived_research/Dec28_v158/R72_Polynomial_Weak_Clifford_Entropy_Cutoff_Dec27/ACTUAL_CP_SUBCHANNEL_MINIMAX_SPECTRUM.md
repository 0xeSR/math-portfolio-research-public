# Sharp actual-instrument minimax information spectrum via dressed canonical jump covariance

December 28, 2026. Strengthens the root-audited arbitrary local CPTP ultraweak spectrum theorem and the operational smooth-cap tradeoff. The approximant is now an ACTUAL CP SUBCHANNEL of the physical channel, not an independently approximating nojump-free map. This yields sharp minimum worst-case rejection probability for a physical Stinespring-environment acceptance test subject to a Choi spectral cap. Key lemma: factor each actual normalized one-jump bin by its common nojump product; dressed jump Kraus operators are SIMILARITY conjugations by nonunitary nojump histories. Their trace is invariant under similarity, and local positive similarity has only second-order normalized Hilbert–Schmidt norm change on every unitary Weyl basis element. Thus exact two-design heatbath covariance and Choi operator-cap concentration survive the nojump filters without additive errors large relative to entropy gain.

## 1. Precise operational theorem

Retain exactly the assumptions and variables of root-audited /agent_notes/R72_ARBITRARY_CPTP_ULTRAWEAK_INFORMATION_SPECTRUM_DEC28.md: arbitrary fixed local d≥2; native local independent exact pair unitary 2-design gates on deterministic connected graph with constant edge coverage, partial matching and all idle sites allowed; arbitrary deterministic local CPTP channels with p_max=n^-ω(1), independent formal local normalized Choi eigenvalue draws, information I_full, non-dominant count K. K_n deterministic high-probability upper bound, m_n→∞, (K_n+1)ln n=o(m_n≤ln q), q=d^(2n). This implies total impurity μ=O(K_n+1)=o(n/ln n), and polynomial μ bound redundant as previous. Arbitrary physical depth and arbitrary rate interleaving/minimum rates. Define for actual TP channel Φ and target h_n∈[0,ln q]

    L_sub,Φ(h_n) = inf { ||Φ−Ψ||_diamond :
                         Ψ CP, Φ−Ψ CP, ||J_Ψ||∞≤e^(-h_n) }.

This is full diamond norm, not half; CP subchannels trace-nonincreasing automatically. Then

    Pr[I_full≤h_n−m_n]−o_p(1)
       ≤ L_sub,Φ(h_n)
       ≤ Pr[I_full<h_n+m_n]+o_p(1).

If probability in that threshold window tends zero, then L_sub,Φ(h_n)=Pr[I_full<h_n]+o_p(1). Equivalently maximal worst-case acceptance probability of an ACTUAL instrument branch Ψ with Choi cap e^-h_n is Pr[I_full>h_n]+o_p(1), since

    ||Φ−Ψ||_diamond = ||I−Ψ†(I)||∞ = 1−λ_min(Ψ†(I)).

The worst-case acceptance inf over all input/reference states equals λ_min of system effect, so exact complete-reference minimax. Any CP Ψ≤_CP Φ is a physical environment measurement branch of a Stinespring dilation of Φ: choose canonical Kraus environment from Choi spectral decomposition, effect (transpose convention) J_Φ^(-1/2) J_Ψ J_Φ^(-1/2) on its support lies [0,I], and measuring it produces Ψ. No need know input. Choi cap is equivalently Ψ≤_CP q e^-h_n Rτ. Thus this is a spectrum law for accepted physical subchannels with bounded max-relative channel divergence, stronger than previous unconstrained CP approximate tradeoff.

Proof uses all prior canonical grouping, nojump concentration, favorable coarse pattern scalar probability, near-TP effect/output estimates and heavy lower. We supply the new exact actual-bin Choi cap lemma and complete subchannel selection.

## 2. Exact dressed Kraus decomposition of a normalized one-jump bin

Work after-active grouped residual representation, so every nontrivial canonical noise at active pair after its gate. Use previous notation A0_i=√(I−Q_i)/√(1−p_i), A_{i,r}=K_{i,r}/√p_i for jump Kraus, normalized CP jump Jmp_i=Σ_r Ad_A. A0 positive invertible, ||A0−I||,||A0^-1−I||≤C p_i. Canonical orthogonality gives Σ_r |τ_local A_{i,r}|²≤C p_i². At any layer j within bin write full normalized nojump local tensor B_j=⊗_(active sites i) A0_i (identity elsewhere), ideal layer U_j. Let

    V_t = B_t U_t … B_1 U_1

be exact physical normalized nojump operator from bin start through row t; V_0=I. Global stopped nojump concentration from prior theorem guarantees, simultaneously for every bin and local nojump prefix/interval, V_t is O(h0)-close in op to corresponding ideal unitary, h0=e^-a/16, a=ln1/p_max (adjust constants for grouped rates). This holds because in input interaction frame all interval products P_b P_a^-1≈I and scalar product losses O(Σp_i²). Both ||V_t||,||V_t^-1||≤1+C h0 on global event.

For exactly one normalized category jump at site i in row j with Kraus r, actual local layer Kraus B_j^jump replaces A0_i by A_{i,r} and keeps other nojump sites. The full actual normalized one-jump path Kraus is

    K_(j,i,r)=B_T U_T … B_(j+1) U_(j+1) B_j^jump U_j V_(j−1).

Factor exact common final nojump V_T on left:

    K_(j,i,r) = V_T D_(j,i,r),
    D_(j,i,r) = V_(j−1)^−1 U_j† C_(i,r) U_j V_(j−1),
    C_(i,r) = A0_i^-1 A_(i,r) embedded at that site.

Indeed V_T^-1 K=V_(j−1)^-1 U_j† B_j^-1 B_j^jump U_j V_(j−1), and all other local nojump factors cancel exactly by tensor locality. This avoids an error approximation on each Kraus path. For C local family,

    Σ_r τ C_r† C_r ≤1+C p_i,
    e_i=Σ_r |τ C_r|²≤C p_i²,
    Σ_r C_r C_r† ≤C_d I.

First and third by A0 inverse cap and normalized jump trace/output bound. Second by τ C=τ A+τ((A0^-1−I)A), canonical orthogonality bound and HS Cauchy–Schwarz. Similarity conjugation of C by any invertible V preserves its normalized trace exactly, hence identity covariance e_i never receives contributions from larger nojump rates in earlier rows.

For a fixed posterior one-jump location law π_i in bin (from favorable coarse pattern), actual normalized CP bin map on incoming Choi J is

    J_out = (V_T⊗I) Y (V_T†⊗I),
    Y = Σ_i π_i Σ_r (D_(i,r)⊗I) J (D_(i,r)†⊗I).

V_T common deterministic given the bin gates, regardless jump location/Kraus. On global nojump good event its output cap multiplies by only1+O(h0). All challenge is exact op cap of Y.

## 3. Positive local similarity second moment: no first-order amplification

Let A=A0 positive, ||A−I||≤C p. For any local unitary Weyl basis element W (including identity), similarity S_A(W)=A^-1 W A has normalized HS norm squared

    ||S_A(W)||_(2,τ)^2 = τ(W† A^-2 W A²).

Write A²=I+E, ||E||≤C p, and A^-2=(I+E)^-1=I−E+E²(I+E)^-1. Expand normalized trace:

    τ[(I−W† E W+O_op(p²))(I+E)]
       =1+τ E−τ(W† E W)+O(p²)=1+O(p²),

uniform all W, since W unitary and trace invariant. For identity exactly1. Also S_A(I)=I and τ S_A(X)=τ X, so it preserves identity and traceless subspaces exactly, and no cross component is created. For tensor pair nojump A_u⊗A_v acting on product Weyl label, norm squared product of corresponding local values≤1+C(p_u²+p_v²). This holds although similarity is not a CP map on operators; it is a linear transformation of Kraus operator vectors.

Consider backward propagation of a global Pauli/Weyl operator-vector covariance that is diagonal in product Weyl basis through one earlier normalized nojump layer V=B_j U_j. Similarity V^-1 X V=U_j† B_j^-1 X B_j U_j. For each diagonal input product label, deterministic local similarity acts within each site's identity/traceless sector, hence within each active pair's identity/traceless sector. Exact fresh pair 2-design conjugation covariance twirl makes the pair output covariance diagonal, identity unchanged if pair input identity, otherwise uniform over nonidentity pair labels, weighted by HS squared norm after similarity. Disjoint pair twirls independent, idle sites no nontrivial B after grouping. Therefore global diagonal covariance transfer has nonnegative entries exactly the ideal gate heatbath transition column from that input label multiplied by weight at most

    Π_active pairs [1+C(p_u²+p_v²)].

Global identity label weight exactly1 and remains separate, nonzero labels never leak to identity because similarities preserve global trace. Averages of previous diagonal covariances maintain diagonality. Entrywise nonnegative domination allows multiplication of these transitions across any deterministic fresh stretch: resulting nonzero covariance vector bounded entrywise by exp(C Σ_gap p_i²) times ideal heatbath on its incoming nonzero covariance. No signed cancellation required. This is distinct from ordinary nonunital noise channel twirl; the similarity's trace preservation and first-order norm cancellation are decisive.

## 4. Fresh-gap conditional dressed-jump mean, arbitrary Choi reference

Fix sampled row j≥L=C_b n from bin start. Condition on all gates through row j−L (call prior exact nojump V_prev), and consider last L ideal gate layers ending j as fresh independent. At current jump location i active in row j, initial local C_r family embedded on its site. Exact fresh U_j pair covariance twirl kills identity/traceless cross and yields diagonal global Weyl covariance with identity weight e_i≤C p_i² and nonzero total ≤1+C p_i. Other current disjoint gates have no effect. Back-propagate through L−1 earlier fresh normalized nojump layers using section 3. Choose L with sufficiently large fixed constant so the ideal heatbath on nonzero labels over these L−1 rows has each probability ≤1/(q−1)+ε_n, ε_n≤e^(-3n ln(d²)); constant edge coverage/reversal holds. Thus at the start of this fresh stretch, before similarity by prior V_prev, the averaged dressed Kraus covariance is diagonal with identity weight e_i and each nonzero coefficient ≤

    (1+C p_i) exp(C Σ_gap p²) [1/(q−1)+ε_n].

Since Σ_gap p²≤Σ_all p²≤p_max μ→0, multiplicative factor1+o uniform. The identity weight e_i exact unchanged. Earlier possible fixed ideal frame is included in V_prev, no gate conditional dependence on fresh stretch.

Suppose prior V_prev near ideal in op so ||V_prev||,||V_prev^-1||≤1+C h0. Incoming J PSD cap R, reference marginal ≤(1+C h0)^B τ_R on prior good normalized pattern bins. Similarity by V_prev sends each Weyl P_x to V_prev^-1 P_x V_prev. The identity stays I, and complete mean action on J of summed nonzero Weyl Kraus terms has scalar upper from full Weyl twirl:

    Σ_x (V_prev^-1 P_x V_prev⊗I) J (...)†
      = (V_prev^-1⊗I) [Σ_x(P_x⊗I) J' (P_x†⊗I)] (V_prev^-1†⊗I),
    J'=(V_prev⊗I)J(V_prev†⊗I),
    Tr_A J'≤||V_prev||² Tr_A J≤(1+o)τ_R.

Full Weyl twirl Σ_x Ad_(P_x⊗I)(J')=q τ_A⊗Tr_A J', so after inverse conjugation cap ≤(1+o) I_(AR) (since q τ_A⊗τ_R=I). Therefore actual dressed-jump sample mean conditional all earlier gates is Loewner

    E X_(j,i) ≤ (1+o) I/q + C p_i² R I.           (A)

This is the exact physical dressed-jump mean, NOT approximating nojump operators by identity. It includes arbitrary entangled input J and only its reference marginal bound. Importantly the identity error is tied to local current p_i, not global p_max or accumulated h0: trace-preserving similarity precludes leakage from larger earlier rates.

Uniform sample cap for concentration: conditional prior near-ideal V_prev, the fresh L-row normalized nojump product/operator inverse norms ≤exp(C n L p_max)=1+o deterministically (since a≫ln n), so V_(j−1), inverse bounded by constant even without conditioning on future nojump success. Local C family output cap C_d, so Σ D_r D_r†≤C_d' I and X_(j,i)≤C_d' R I. Within-row deterministic posterior convex mixture same cap and mean, replacing p_i² by max relevant.

## 5. Weighted concentration with predictable frame stopping: actual bin cap

Fix favorable occupied bin class with raw lower surprisal r, conditional class mass w_r, posterior bound r_bound=e^-r/w_r, row weights ω_j≤n r_bound. Since p_i/(1−p_i)=Z_bin π_i, Z_bin≤C ε≤C, all eligible p_i≤C π_i≤C posterior probability≤C r_bound. Thus mean cap (A) ≤A_ref/q+C r_bound² R, A_ref=1+o, uniform. Prior reference condition from actual approximate-effect event as explained section 6.

For each residue of rows modulo L, discard early j<L, and define stopped/filtered sample at j≥L: if its prior V_(j−L) is not near ideal (known before last L fresh rows), set sample zero; otherwise take actual dressed-jump sample. This indicator measurable with respect to gates through j−L. Previous residue samples use only gates through their own rows ≤j−L, so condition all available through j−L; last L remains independent, and section 4 gives conditional mean bound and deterministic cap C_d' R when good, zero otherwise. Even if zero-weight rows make gap longer than L, condition extra earlier rows and use exactly last L. No need future-conditional nojump event. Weighted matrix Hoeffding/Chernoff argument exactly section 3 of R72_FULL_EXACT_DESIGN_INFORMATION_SPECTRUM_OP_CAP_DEC28.md: δ=1/n, θ=δ/(C_d' R ω_max), conditional mean cap μ=(A_ref/q+C r_bound² R), sample θ-weighted cap≤δ. Golden–Thompson iterate per residue then union L yields failure exp(−Ωn), with stopped sum cap

    ||Y_stopped,late||∞ ≤ (1+1/n) μ + C R n L ω_max/δ.

On global nojump-good event all bin-local previous frames near ideal simultaneously, so stopped samples exactly actual. Early discarded rows on this event have sample cap C_d' R (no future randomness needed for deterministic bound) and total mass≤L ω_max. Restore common V_T near ideal by section 2, multiplying cap (1+O(h0)). Therefore ACTUAL normalized one-jump bin satisfies on mgf+nojump successes

    R_new ≤ (1+O(h0)) [ A_n/q + C R (r_bound²+n^4 r_bound)],
    A_n→1.                                                  (B)

The mgf failure is uniform conditional prior bin gates; global nojump failure handled separately. No cap error term proportional to h0 R: h0 only multiplicative common-frame factors in baseline and r-dependent coefficient. This is the crucial improvement over nojump-free approximate cap. Even if r_bound tiny e^-αn much smaller than h0=e^-a/16 from larger noise elsewhere, gain remains correct.

## 6. Actual normalized pattern effect/output cap and recursion

Use prior root-audited broad posterior favorable patterns, class count/surprise, and nojump-free normalized jump effect/output concentration. Need one small strengthening explicitly: per-bin actual normalized map Ψ_B differs O(h0) from nojump-free map Φ_B^0 not just in diamond but also in complete operator ∞→∞ norm. Indeed nojump segment Ad_K−Id has both diamond and complete op norm≤||K−I||(||K||+1), with ||K−I||=O(h0); fixed local normalized jump CP map has both norms≤d. Per-branch one-jump comparison telescopes two such segments and partner A0, both norms O(h0); averaging preserves. Empty bin same. Changing ideal unitary frames preserves both. Hence actual bin effect AND output on identity each I+O(h0) in op on their respective concentration and global nojump successes; effect via diamond difference, output via complete op difference (not from diamond alone). Actual partial composition reference marginal≤(1+C h0)^B τ, effect/output final nearI. Weak bins cap growth≤1+C h0, empty similarly. This supplies the reference hypothesis in section 4 for subsequent fresh bins.

Strong classes g_i=max(0,r_i+ln w_i−C_1 ln n) with C_1 sufficiently large as prior. For strong g>0 r_bound≤n^-C1, so coefficient in (B)≤n^-2 e^-g for large n after constants. Iterate across ACTUAL normalized bins, rescale by (1+C h0)^#bins to absorb weak and common nojump multiplicative factors. Starting normalized Bell Choi cap1, final ACTUAL normalized pattern Choi satisfies

    ||J_(Ψ_P)||∞ ≤ (1+o)/q+(1+o) exp(−Σ_i g_i)       (C)

on success, uniformly favorable patterns. Geometric baseline from b_max≤n^-2, B h0→0 since B poly and h0 superpoly. On prior effect/output good and cap successes, all intermediate reference caps valid. Use conditional union over occupied strong bins (at most K_n) and their residues, failure o uniformly fixed pattern; global nojump event and effect/output failures superexponential as prior. No union over all patterns. Exact actual CP normalized histories, no approximating map in (C).

## 7. Actual subchannel minimax upper

For target h_n≤lnq and working margin m=m_n/2, select favorable scalar patterns containing high history I_B≥h_n+m, so as prior their deterministic gains Σg≥h_n+m/2; total selected scalar mass s_high≥Pr[I_B≥h_n+m]−o. For each realized gate circuit retain only those selected patterns whose all good events (nojump, effect/output, cap) hold. Uniform success probability gives retained scalar mass s_g=s_high−o_p by expected mass loss and Markov. Actual retained CP subchannel

    C=Σ_(retained patterns) w(P) Ψ_P

satisfies C≤_CP Φ exactly (positive actual canonical CP history decomposition; gate-dependent acceptance allowed). By (C), J_C≤(1+o) s_g e^-h_n I≤(1+o)e^-h_n I, and C†(I)≥(1−o)s_g I from actual normalized near-TP effects. Uniform deterministic o bounds chosen from concentration. Rescale Ψ=C/(1+ε_n) with ε_n→0 high enough for cap. Then Ψ≤_CP C≤_CP Φ and ||J_Ψ||∞≤e^-h_n EXACT, worst-case acceptance λ_min(Ψ†I)≥(1−o)s_g. Therefore

    L_sub,Φ(h_n) ≤ ||Φ−Ψ||_diamond
                   =||I−Ψ†I||∞
                   ≤1−s_g+o ≤Pr[I_B<h_n+m]+o_p.

No nojump-free approximant used in selected accepted subchannel, only actual normalized CP patterns. This is the strengthened minimax upper.

## 8. Lower and physical spectrum transfer

The heavy rank lower from R72_OPERATIONAL_SMOOTH_CHOI_SPECTRUM_TRADEOFF_DEC28.md applies to ANY CP approximant cap e^-h, hence also CP subchannel. Select favorable low patterns containing I_B≤h−m; all other histories within width K_n, no tail class. Number≤e^(h−m+K_n), Kraus marks multiply≤(d²−1)^K_n, rank≤e^(h−m+C K_n). Actual Choi mass on span P≥Pr[I_B≤h−m]−o_p from normalized actual pattern near-TP trace. Any accepted Ψ cap e^-h puts mass≤e^(−m+C K_n)=o there. Bell test ||Φ−Ψ||diamond≥Tr P(J_Φ−J_Ψ), uniform. Transfer grouped Bernoulli to full physical local Choi eigenvalue information at margins m_n/2 exactly as prior row grouping OR coupling/conditional entropy and eigenmark entropy O(μ). Actual original channel differs from grouped residual with initial unitary removal O(np_max) diamond; for subchannel inclusion must not merely replace Φ by nearby channel. Handle this carefully: retain initial physical idle product Γ exactly, post and precompose actual selected grouped CP subchannel by Γ and deterministic final carriers. Since Γ TP, Choi cap preserved by CP unital reference transpose; acceptance effect lower preserved by unital Γ†. Actual full Ψ≤Φ exactly under exact grouping. For lower, initial Γ can be removed up to product unitary diamond o and heavy support test comparison with original Φ; lower only uses Choi cap of arbitrary candidate and actual Choi mass on same rotated low support, perturbation o. Thus stronger CP-subchannel requirement survives idle restoration without false closeness-order implication.

## Scope and status

This candidate proves sharp physical environment-instrument minimax success spectrum for arbitrary local nonunital CPTP ultraweak noise under same audited resolution assumptions. It uses standard CP Radon–Nikodym, exact similarity covariance and matrix Chernoff; no claim of arbitrary fixed or polynomial-scale sharp window. The previous unconstrained CP approximation tradeoff and replacement law follow at their exact scopes; this is a genuine stronger actual-subchannel result. Pending independent parent audit. Historical priority/external review/Lean unconfirmed. AI-assisted research.


### Self-audit clarification: no conditioning on global future nojump event

For the bin-by-bin cap recursion, fix a deterministic favorable scalar pattern. At the beginning of each bin, condition ONLY prior bin gate data. If incoming actual Choi does not meet deterministic cap/reference bounds from the induction, mark that prior step failed and stop the cap recursion. Otherwise J is fixed with those bounds and current gates remain independent. Within current weighted Chernoff residue, the filtered sample indicator checks V_(j−L) using current bin gates through that row (all preceding residue samples measurable then), not any future nojump success. Thus the conditional mgf bound is unconditional over last L gates. Conditional probability of its stopped-mgf failure ≤exp(−Ωn) for every valid incoming J. On the single global nojump-good event, every bin-local interval/prefix and common V_T is near ideal, so no filters activate and all actual cap recursions follow whenever these conditional mgf bounds and local effect/output successes hold. Union probability over a fixed pattern's first cap failure is bounded by K_n exp(−Ωn), plus separately global nojump and local effect/output failure probabilities. No future event is included in any fresh conditional law. Gate-dependent acceptance is per realized known circuit, not one universal environment POVM chosen before gate draws.


## Independent root written mathematical audit Dec28 01:42 UTC — PASS actual CP-subchannel scope
Exact one-jump local replacement factor B_j^-1 B_j^jump cancels partner sites, leaves C=A0^-1 A_r. Full physical Kraus factor V_T D with D=V_(j-1)^-1 U_j† C U_j V_(j-1) confirmed by ordered product inversion. C normalized HS sum≤1+O(p), identity covariance O(p²) by canonical orthogonality and near-identity inverse. Similarity preserves trace exactly, annihilates no nonzero trace label leakage, and for unitary Weyl W, τ(W†A^-2 W A²)=1+O(p²) by cancelling first linear trace. In a fresh reversed layer deterministic local similarity stays within each identity/traceless sector, followed by exact pair 2-design twirl, covariance diagonal, ideal transition times at most 1+O(sum pair p²). Entrywise nonnegative multiplication dominates weighted heatbath, identity fixed. Current active pair initial twirl diagonalizes trace/nontrace and nonzero labels; subsequent L−1 gap yields approximate uniform nonzero coefficients. Prior nonunitary V_prev similarity preserves identity and bounded norms, reference marginal of V_prev J V_prev† ≤(1+o)τ, full Weyl twirl mean cap (1+o)/q plus local p_i² R not global-nojump hR. Fresh stretch conditioned ONLY earlier row, sample predictable filter makes mean/cap valid even without conditioning future global nojump event, recent L norms worst-case e^{O(n L pmax)}≈1. Weighted residue Chernoff and common terminal V_T factor preserve actual cap with multiplicative h, no additive R term. Approximate per-bin complete operator norm used for output cap (not diamond alone), real effects nearI and actual weak cap; high strong recursion geometric baseline, prior bounded reference. Gate-dependent actual selected normalized physical CP pattern sum C≤Φ and rescale preserves genuine CP subchannel; acceptance effect≥s_g−o, full diamond remainder norm=1−λ_min effect. Heavy rank lower uniform and arbitrary h same prior. Exact initial idle Γ retained by TP precomposition (reference transpose CP unital, Γ† preserves lower acceptance), correct no false near-channel CP order. Physical ensemble measurement realization by canonical Stinespring/CP Radon-Nikodym, gate-dependent not universal POVM; no arbitrary fixed-noise claim. Thus exact minimax actual-instrument information spectrum at all target h under previous ultraweak hypotheses. No historical priority/formal/external proof.
