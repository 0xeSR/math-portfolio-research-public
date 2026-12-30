# All-order finite interleaved polynomial and ultraweak CPTP complete spectrum, every fixed β>1

December 28, 2026. Integrated candidate completing arbitrary FINITE ordering of ordinary polynomial near-unitary noise blocks and ultraweak arrays. New analytical reference whitening resolves the leading-rare orientation without requiring ordinary output on identity close in operator norm. Noisy spacers retain their actual noise, except b final rows whose total diamond perturbation o(1), and provide multiplicative Choi purity upper. Physical prefix of first ordinary block smooths CP clipping tails. Proof combines previously audited arbitrary CPTP ultraweak dressed cap and one-scale ordinary entropy lemmas, and the new noisy-spacer and reverse-dressed arguments. Exact arbitrary reference, no CP-suborder claim for original circuit through deleted boundary rows.

## 1. Theorem

Fix local d≥2, connected graphs on n sites, deterministic partial matching schedules with every graph edge used at least once in every b consecutive layers (fixed b), independent active pair gates arbitrary exact unitary 2-design distributions. All sites including idle receive specified deterministic CPTP local noise.

Circuit consists of finitely many consecutive stages in ANY order, at least one ordinary stage. Each ordinary block j has homogeneous local N_(j,n), p_j=Choi impurity=n^(−β_j+o(1)), fixed β_j>1, a_j=ln1/p_j, depth t_j p_j a_j→c_j>0. Let c_ord=Σ c_j (fixed finite sum). All other stages are arbitrary ultraweak arrays, maximum physical local impurity n^-ω(1), arbitrary site/time support/rates/duration; combine consecutive arrays. Independent scalar formal local Choi eigenvalue draws across all locations define total ultraweak information I_rare and non-dominant count K_rare. Assume deterministic K_n with Pr[K_rare>K_n]→0 and (K_n+1) ln n=o(n); assume I_rare/n⇒Y and Pr[Y=2 ln d−c_ord]=0. (If threshold negative, limit zero automatically.)

Then actual full channel Φ three complete half diamond distances to optimal replacement, actual restart, and τ converge in probability to

    Pr[c_ord + Y < 2 ln d].

This includes any finite interleaving of ordinary polynomial stages and arbitrary ultraweak scales, leading/trailing rare arrays unrestricted. No requirement β>2, no macroscopic lower log-rate on leading rare, no prescribed clean spacers. No growing number of ordinary blocks, β≤1, polynomial critical resonance, or fixed-noise claim.

## 2. After-active grouping and modified boundary spacers

For partial matching, every site active within b rows. Group physical local channels between successive active gates immediately AFTER previous active gate (commute through other-site dynamics), each group ≤b. Initial pre-first-active product per stage involves O(nb) physical slots; remove up to deterministic product-unitary carrier at diamond cost O(n pmax_stage)=o(1) for all ordinary β>1 and ultraweak. Move deterministic carrier along site to first subsequent active gate, or final product unitary; exact design moments and independence preserved. If a short rare stage has sites never active, all its ≤nb local noise residuals negligible similarly; entropy contribution O(n h(pmax))→0. Grouped impurity y=s+O(s²), s=sum of group physical impurities, by prior canonical polar first-order ent fidelity and top Choi eigenvalue Schur; grouped Σ y≈physical Σ p, Σ y²≤C_bΣp², zero if all unitary. Ordinary grouped nonzero y_i∼p_j, total grouped impurity nt_j p_j+O(nt_j p_j²+np_j), so exact earlier weighted/no-density ordinary collision and prefix lemmas apply (homogeneous fixed β is special). Rare physical full Choi info differs o_p(n) from grouped Bernoulli info by independent physical OR vs grouped indicator coupling (mismatch prob O(pmax μ)), conditional within-group entropy O(μ ln2^b), eigenmark entropy O(μ ln(d²−1)), omitted initial O(nb h(pmax))=o; μ=O(K_n+1)=o(n). Count bound transfers. These are the prior root-audited grouping arguments; arbitrary zero rates allowed for rare.

Let leading ultraweak array before FIRST ordinary block be A_pre (may be absent); no spacer needed at this particular boundary because we use reverse cap composition directly. All remaining stages (beginning first ordinary) called interior. Between every adjacent interior stage choose a spacer of L=C_b n physical rows carved from an adjacent ordinary block. Both ordinary depths t≫n and finite boundaries, so possible. Retain ALL actual grouped residual noise in spacer except FINAL b rows set to identity (deterministic polar carriers retained via absorption). These b clean rows cover every site. Deletion diamond cost O(nb p_j)=o(1) per boundary, finite total. Main ordinary block t reduced O(n), its supplied entropy coefficient unchanged since L p_j a_j=O(np_j a_j)→0 β>1. Spacers themselves have total entropy o(n) (ignored in gain), although expected fault count n²p may diverge. Gate sets independent, coverage still. Modified circuit diamond-close original pointwise up to deterministic carrier redefinition; min/τ distances Lipschitz, restart triangle. We prove profile for modified circuit; not claiming final constructed accepted CP branch lies below original before deletion.

## 3. Exact noisy-spacer operator-space upper twirl

Detailed reproof of /agent_notes/R72_NOISY_SPACER_TWIRL_INTERLEAVING_BETA_ONE_DEC28.md sections 2–4, extended to partial matching after-active grouping. For any fixed CP B on system dimension D=d^n, let T=B†_HS B, operator-space positive matrix in normalized HS Hilbert space dim q=D². Frobenius relation Tr T=q Tr J_B². Set α_B=||B(I)||_(2,τ)². For any global unitary Weyl W, positivity of 2×2 block under CP B gives B(W)=B(I)^1/2 K B(I)^1/2, ||K||≤1; Schatten Hölder yields ||B(W)||_(2,τ)≤||B(I)||_(2,τ). Thus all diagonal entries T in product Weyl basis ≤α_B.

Average backward through actual noisy spacer S: E S† T S. First backward b clean rows exact local 2-design twirls. A local twirl on operator-space matrix kills any offdiag element with differing pair labels (cross identity/traceless vanish, distinct basis in traceless trace zero), diagonalizes equal pair labels to identity block or uniform traceless block; a global offdiag survives only while its differing sites not yet covered. After these b rows all sites covered, so global diagonal. Trace preserved and identity entry α_B exact. Every diagonal ≤α_B by convex local heatbath average of original diagonal, no offdiag-to-diagonal contribution. Subsequent noisy backward row: disjoint active local M=N_u⊗N_v, TP, nearId in induced local norms O(p) after carriers. On diagonal vector t of pair labels (complement fixed), M† T_diag M then exact fresh gate twirl gives

    t'_0 = t_0 + Σ_(b≠0) |M_(b,0)|² t_b,
    t'_a (a≠0) = (1/(m²−1)) Σ_(b≠0) t_b Σ_(a'≠0)|M_(b,a')|²
               ≤ (1/(m²−1)) Σ_(b≠0) t_b,

m=d² pair dimension, M_(b,a)=<P_b,M(P_a)> normalized HS. TP identity ROW M_(0,a)=δ_(a0). Identity COLUMN nonzero leakage Σ_(b≠0)|M_(b,0)|²=||M(I)−I||²=O(p²). For nonzero row b, sum_a |M_(b,a)|²=||M†(P_b)||²≤1 by unital CP Schwarz of M† on unitary P_b. Thus local nonnegative transfer dominated entrywise by P_pair+E_pair, ideal heatbath plus E only row a0, columns b≠0, with induced ℓ1,ℓ∞,ℓ2 norms O(p²), identity column exactly fixed. This is correct BACKWARD orientation t(output label b)→t'(input label a), no assumption M unital. Other sites idle identity. Each active-pair noise+twirl restores diagonal on pair, complement already diagonal, so global diagonal preserved even partial. Tensor disjoint pairs gives comparison K_j=P_j+E_j positive entrywise, |E_j|_(1,∞,2)≤Π_active(1+Cp²)−1=O(np²), |K_j|_(1,∞,2)≤1+O(np²). Global identity column fixed exactly, so nonzero restriction has no feedback from identity t0. Iterated actual positive diagonal transfer bounded by comparison product.

### Stable relative-uniform nonzero mixing

Restrict K_j to nonzero labels q'=q−1, P_j bistochastic there, P products on zero-sum ℓ2 contract over fixed coverage windows by κ<1 (prior root-audited graph gap). Let ε_j=O(np²), λ=Σ_spacer ε_j=O(n L p²)=O(n²p²)=n^-Ω(1). Positive x_j=K_j x_prev, μ_j=||x_j||1/q', z_j=x_j−μ_j1. Then μ_j≤exp(λ)||x0||1/q'. Exact

    z_j=Π K_j Π z_prev + μ_prev Π E_j 1,

where Π zero-sum projection commutes P. On zero-sum, ΠKΠ z=P z+Π E z, hence ∞ norm ≤(1+2ε_j)||z||∞. Product over fixed gap block differs ℓ2 from ideal product O(Σ_block ε_j)=o(1), contracts ≤κ'<1 eventually. Therefore transient propagated z0 has ∞≤ℓ2≤C e^-cL ||x0||1. Source term ∞≤2 ε_j μ_prev, propagated by future ∞ factors exp(2λ), total O(λ)||x0||1/q'. Thus at final all coordinates

    x_final(a)≤(1+Oλ)||x0||1/(q−1)+C e^-cL ||x0||1.

Choose L=C_b n sufficiently large so exponential error ≤e^-C' n arbitrary fixed C'. Initial x0 nonzero mass≤Tr T=q Tr J_B². Global identity coordinate upper independently by α_B exp(λ) using whole-vector max initial ≤α_B and each K row norm. Hence averaged operator-space matrix diagonal satisfies Loewner

    E S† T S ≤ (1+Oλ) α_B P0
               + [(1+Oλ) q Tr J_B²/(q−1)
                    + e^-C'n q Tr J_B²] Pperp.

No perturbative additive polynomial error at scale q^0 in nonzero sector; source retained relative uniform scale, transient exponentially small. No assumption actual defect-free stretch or gap-conditioning on noisy outcomes.

### Composition consequence

For CP maps A,B independent of spacer gates, normalized Choi purity of BSA is q^-1||B S A||_F². Apply above upper to A A†; ||P0 A||_F²=||A†(I)||_(2,τ)², ||A||_F²=q Tr J_A²:

    E_S Tr J_(B S A)^2
      ≤ (1+Oλ) α_B ||A†I||²_(2,τ)/q
         +(1+Oλ) [q/(q−1)] Tr J_B² Tr J_A²
         +e^-C'n q Tr J_B² Tr J_A².

For bounded-effect CP maps individual purities O(1), choose C' large so q-scaled error exponential small. This gives multiplicative entropy exponent plus uniform baseline with polynomial error. First moment exact E S=Rτ because final b clean rows exact global depolarization (local first-moment pair depolarizers commute on individual sites, all covered), preceding noisy S TP. Thus E_S Tr J_(B S A)=Tr J_B Tr J_A exactly.

For lower rank, retain actual CP low-count spacer subchannel G_sp with count≤k_sp=o(n/lnn). Mean µ_sp=O(n L p)=O(n²p), µ_sp ln n/n→0 β>1; choose k_sp=ceil(2µ_sp+n^ε), fixed 0<ε<1, Chernoff scalar tail→0. Kraus path count≤Σ binom(nL,k)(d²−1)^k=exp(o(n)). Expected trace of each normalized categorical CP pattern equals trace input, even partial matching: each active fresh pair first twirl decouples pair τ from outside, local normalized category maps have trace1 on τ, idle no map, sequential expectation preserves arbitrary global input trace. So expected low-subchannel effect w_good I exactly; final independent b clean rows depolarize output, E G_sp=w_good Rτ exact, w_good→1. CP subchannel effect≤I. This supports trace mass/rank lower across noisy spacers.

## 4. Interior Choi purity and one-sided smooth cap

Reserve actual noisy input prefix Π of o(t_first) rows from first ordinary block (after leading rare, no spacer between); independent of all remaining interior gates and leading rare gates. We require fixed-witness backward op smoothing for any independent PSD cap constant with normalized trace≤n^-c, c>0 fixed. Prior resolver uniform-depth comparison needs only np→0 β>1; comparison-only tree works at polynomial trace by choosing fixed high gain g0 large, 1<g<g0 huge enough low losses, r=ceil(8 ln n/ln g) blocks, m0=max(Cn,C' ln n/(np)). Every branch exponent≥(c/2)lnn (r ln2 small), union r2^r exp[-(g0−g)c ln n/2]→0 choose g0 accordingly, H≥r/4 good branches exponent≫n, poor cap Bin tail→0. Distinguished pair fault comparison per block with trace Chernoff uniform u≥c ln n, actual resolver transfers whole prefix. T=r m0, T/t=O(np a ln n+a ln²n/n)→0. Partial before-active regrouping/common base fault/no-density row averaging as prior ordinary weighted theorem; terminal true noise trace factor exp(O(np)) negligible. No forward op comparison or β>2 requirement.

Remaining interior actual conditional CP map Λ_P for fixed favorable joint scalar patterns of INTERNAL ultraweak arrays (all rare arrays after first ordinary starts, including final) consists ordinary CPTP stages, actual noisy TP spacers, rare normalized CP maps. Favorable rare patterns as root-audited ultraweak theorem: no multi-hit bins, broad posterior, total count≤K_n, pattern surprise o(n), scalar mass1−o; normalized effects/output nearI op uniformly in probability/expectation, superexp failures dominate deterministic exp(poly) map norm. Thus Λ_P effect nearI w.h.p, expected normalized trace≤1+superpoly error. Its output on τ is trace-closeτ uniformly in probability/expectation: each ordinary/noisy spacer actual TP stage sends τ closeτ by squared-impurity HS lemma (Σ p² small; see ordered mixed note), each rare favorable map sends τ closeτ and has norm≈1; finite composition telescope, failure norms handled as above. No assumption Λ_P(I) close I in op.

Select CP G≤Λ_P by keeping each ordinary stage's actual typical/regular CP G_j (counts c_j−η to c_j+η times S_j=n/a_j), rare pattern map actual kept on local cap/effect/nojump successes else zero, noisy spacers full actual TP. Ordinary unscaled noncentered purity bounds below/above saturation from audited weighted ordinary collision:

    E Tr J_Gj≥1−exp(−Ω(S_j)),
    E Tr J_Gj²≤(1+O(S_jp_j))/q + exp[−(c_j−η)n+o(n)].

Baseline singleton errors exponential, overlap baseline1+O(Sp) explicit, no bare o(1) needed. Define ordinary gain A_j=(c_j−2η)n>0, choose η small. Effect≤I, E||G_j(I)||²_(2,τ)≤1+O(S_jp_j) by positive order and output lemma. Rare positive-count favorable actual pattern cap from dressed theorem ≤(1+O(1/n))/q+(1+o)e^-G_Pj, effect/output nearI, trace expectation≥1−poly-small; positive gain≫lnn (broad posterior finite classes r_bound≤e pmax^1/2, tail class huge gain under surprise o(n)). Zero rare count exact near-unitary nojump on success, handled by multiplicative purity1+superpoly, no additive baseline. Set rare maps zero on failures for purity computation, still CP subchannel; local gate events independent spacers/other stages.

Compose through independent noisy spacers section3. Finite-stage recurrence gives

    E Tr J_G≥1−n^-c,
    E Tr J_G²≤(1+n^-c)/q+C e^-H_mid,
    H_mid=Σ ordinary A_j + Σ INTERNAL rare gains,

fixed c>0 depending min(β_j−1), uniform favorable patterns. Proof same multiplication: each positive stage contributes (1+poly-small)/q+residual e^-gain, multiplying previous residuals adds exponents, cross terms with one q^-1 times any positive residual superpoly/exponential small, finite baseline remains (1+n^-c)/q, noisy spacer λ polynomial small. Zero rare stages direct multiplicative cap/HS nearunitary. All composed G effects bounded constant deterministically (ordinary CP≤TP, rare selected maps nearTP or zero), so spacer exponential error controlled. Trace mass exact first moment product and local expected traces. This is the precise power gain lower bound, not an assertion of purity multiplicativity for arbitrary deterministic channels.

Fix slack δ>0 small. If H_mid≥lnq+δn, normalized HS Jensen gives E||J_G−I/q||1≤n^-c' (using above trace/purity). Clip J_G at r=1/q, discarded trace≤this. Otherwise clip at r=exp[−min(H_mid,lnq)+δn], discarded expected trace≤E purity/r≤C e^-δn. Both cases CP G_clip≤G. Actual tail T=Λ_P−G_clip CP has expected normalized Choi trace≤n^-c' (omitted trace + clip), because E Tr J_Λ≤1+superpoly and G trace near1. Effect M=T†I≤2I w.h.p by actual Λ effect bound. Markov gives τ M≤n^-c'' w.h.p independent reserved prefix. Actual backward prefix smoothing yields ||Π† M||∞→0, so

    C=G_clip Π ≤_CP actual interior conditional Φ_mid=Λ_P Π,
    ||Φ_mid−C||diamond→0,
    ||J_C||∞≤r,     C†I=I+o in op.

Choi cap preserved by TP Π precomposition transpose CP unital on reference. Also σ=C(τ) trace→1 and ||σ−τ||1→0 uniformly favorable patterns, since actual Φ_mid output on τ trace close by same finite-stage telescope including Π, and C diamond-close. No output operator cap nearI is claimed; σ may have eigenvalue spikes. This one-sided smooth cap suffices via reference whitening next.

## 5. Analytical reference whitening and reverse rare-before cap

Let normalized actual leading rare pattern map A_pre be absent or favorable from ultraweak theorem, with deterministic scalar gain G_pre=sum strong class gains. Its effect AND output nearI in op uniformly on good gates. C from section4 depends only remaining interior+prefix gates, independent of leading rare gates and scalar pattern. Want cap entropy gain by PREcomposing C with A_pre, so apply actual dressed rare-bin cap recursion to adjoints in reverse orientation.

### Reverse actual dressed cap (orientation detail)

Original after-active grouped bin nojump blocks B_j U_j, B_j positive local tensor A0. Adjoint reverse chronology blocks U_j† B_j (noise BEFORE gate). At jump row reverse actual block U_j† B_j^jump†, relative (nojump block)^-1 times jump block =B_j^-1 B_j^jump†=local C'_i=A0_i^-1 A_i,r†, partner/others cancel. Factor common final reverse nojump product on left; dressed Kraus similarity by earlier reverse nojump prefix W: W^-1 C'_i W. Trace identity covariance O(p_i²) by canonical orthogonality also for adjoints; total normalized HS≤1+Cp_i. Reverse nojump intervals adjoints of forward, near ideal on global event (inverse op too). Fresh L prior reverse rows: backward similarity of reverse block U†B is B^-1 U X U† B, gate twirl THEN positive similarity. Initial local C' may be on idle site; within b rows active, before then maps elsewhere leave it unchanged. First active exact 2-design twirl diagonalizes covariance. Each subsequent gate twirl follows previous local similarity; similarity preserves trace/identity, squared HS norm on unitary Weyl exactly1+O(p²) by trace cancellation, so weighted nonzero heatbath domination as audited forward dressed proof. After final fresh gate twirl, diagonal covariance bounded e_i P0+[(1+o)/(q−1)+ε]Pperp. Last row similarity block diagonal on identity⊕traceless (fixes I, preserves trace), norm≤exp(C n pmax)=1+o, hence Loewner retains e_i P0+same traceless cap1+o. Earlier fixed reverse nojump prefix nearunitary, conjugated Weyl mean reference bound same as forward. Filter samples if prior frame bad (measurable before last L), fresh interval deterministic norm≤exp(C n L pmax)≈1, conditional weighted mgf as prior, no conditioning global future good. Common final reverse nojump nearunitary multiplier1+o. Thus actual normalized rare bin cap recursion valid in reverse on arbitrary incoming positive Choi with reference marginal upper≤(1+o)τ and any op cap R (no lower effect or exact TP required). Weak/empty maps cap contract up to1+superpoly because normalized actual effect/output nearI (adjoints swap). Positive strong gains b_i≤n^-2 e^-g_i, geometric baseline. Full reverse array cap on such input

    cap_final ≤(1+o)/q + (1+o) R exp(−G_pre),

unless no strong bins, then simply (1+o)R. Favored pattern successes uniform incoming Choi fixed independent rare gates; conditional frames stop exactly as actual forward proof. These are actual normalized CP maps, not nojump-free approximants.

### Reference whitening (central new step)

Normalized Choi of adjoint C† has reference marginal

    Tr_output J_(C†) = (C(I))^T / D = σ^T,

with σ=C(τ) as above, not necessarily op-closeτ. Choi cap of C† equals C cap because vectorized Kraus adjoint corresponds swap+complex conjugation, so ≤r. Set ε=n^-1 (or any ε→0 with ln1/ε=o(n)), ω=σ^T+ε τ (strict positive), and purely ANALYTICAL reference filter

    F = I_output ⊗ (D ω)^(-1/2),
    J_tilde = F J_(C†) F.

This is a positive Choi operator (possibly subnormalized). Its reference marginal

    (D ω)^(-1/2) σ^T (D ω)^(-1/2) ≤ I/D=τ

because ω≥σ^T. Its cap≤r/ε since ω≥ε I/D. Thus J_tilde meets precise incoming reference upper for reverse rare cap recursion, with only ln(1/ε)=ln n entropy loss. **No physical filtering of C takes place.** F acts solely on the Choi reference, fixed conditional interior gates. Every subsequent rare adjoint map acts on Choi OUTPUT system and commutes with F exactly; reference marginal remains upper≤(1+o)τ via nearTP effects of rare normalized pattern. C and F independent leading rare gates, so fresh conditional mean unaffected. No forward output op bound needed.

If interior H_mid already above lnq+δn, C cap≤1/q exactly from clip; no need whitening: precomposition by A_pre transpose reference CP map sends I to (A_pre†I)^T≈I, preserving cap1+o; effect nearI, good. If H_mid<lnq+δn, cap r=exp[−min(H_mid,lnq)+δn]. For total high pattern

    H_mid+G_pre ≥ lnq+3δ n,

we have min(H_mid,lnq)−δn+G_pre≥lnq+δn. After analytical filter and actual reverse rare cap recursion,

    J_tilde_final=(A_pre†⊗id)(J_tilde) ≤(1+o)I/q,

because q r ε^-1 e^-G_pre→0 (ln ε^-1=o n). Undo F (invertible), preserving Loewner:

    J_rev_final=J_(A_pre† C†) ≤(1+o) F^-2/q
                              =(1+o) τ_output ⊗ ω_reference.

Take adjoint (swap plus complex conjugation on normalized Choi for CP maps) to actual forward kept composition:

    J_(C A_pre) ≤ (1+o) (σ+ετ)_output ⊗ τ_ref.

Equivalently CP order C A_pre≤(1+o)R_(σ+ετ), where R with subnormalized output is linear CP map X→Tr X (σ+ετ). Since Tr σ→1, normalized state σhat=(σ+ετ)/Tr(σ+ετ) satisfies ||σhat−τ||1→0. Increase scalar domination coefficient if needed to 1+ζ_n≥1, ζ_n→0, so C A_pre≤(1+ζ_n)R_σhat. Actual forward kept effect A_pre† C† I≈I (both nearTP op, positivity), so CP difference's effect (1+ζ)I−kept†I has norm o; diamond norm same. Therefore complete diamond of C A_pre−R_σhat→0 by triangle, and R_σhat−Rτ diamond=||σhat−τ||1→0. This is genuine full-reference, not Choi trace inference.

C≤actual interior CP, so forward kept C A_pre≤actual normalized conditional full Φ_mid A_pre. Physical tail CP diamond≤||A_pre||diamond·||Φ_mid−C||diamond→0 on nearTP rare effects. Thus actual normalized high pattern branch complete mixing. Uniform probability over favorable high patterns; on cap/clip failure but rare effect-good actual normalized branch norm≤1+o, rare effect failures superexponential dominate deterministic exp(poly) norm. Hence expected half diamond→0 uniformly. No diamond adjoint invariance or physical whitening asserted.

## 6. Scalar mixture upper and arbitrary-comparator lower

Joint favorable scalar patterns across all rare arrays have mass1−o, total K≤K_n, surprise o(n) by polynomial pattern count across finite arrays and K ln n=o n. Full physical eigenvalue info I_rare differs o_p(n) from grouped Bernoulli. Finite surprisal classes width1; ordinary scalar bin pattern surprises/count losses o(n), strong gain sum lower bounds rare info up to o(n), unless tail class selected one gain≥3lnq−o n enough. Thus any history I_rare/n>2 ln d−c_ord+2sη+4δ belongs to total high pattern H_mid+G_pre≥lnq+3δn except o mass. Actual full modified channel TP, scalar mixture over rare patterns exact CP (not assumed physical input probabilities). High CP sum approximates scalar mass times Rτ in expected diamond; remainder CP effect≤1−mass+o, so limsup E δτ≤Pr[Y≤2 ln d−c_ord+2sη+4δ]. Send η,δ↓0, boundary atom excluded.

Lower: select ordinary main full-block low-count actual CP subchannels (including reserved prefix) rank exp[(c_j+η)n+o(n)], normalized expected trace→1, effect≤I. Noisy spacer low CP G_sp rank exp(o n), expected scalar depol exact. Joint rare low favorable patterns containing total binary info below (2 ln d−c_ord−slack)n; all histories in selected finite-width patterns have info within K_n=o(n), no tail at low info under favorable surprise. Number joint rare histories≤exp[(2 ln d−c_ord−slack)n+o(n)], Kraus marks exp(o(n)). Compose low CP paths across all stages/spacers, support rank≤q exp[-(slack−sη)n+o(n)] exponential gap. Expected Choi trace per fixed selected rare joint pattern tends1: leading rare map output on τ closeτ in trace by rare nearunital op and superexp failures, so applying first ordinary low CP (effect≤I) changes trace vs τ by o; subsequent independent low spacers expectation w_good Rτ, exact trace product and individual ordinary/rare trace near1. Total conditional trace≤1+o on rare effect-good, failure excess negligible; therefore weighted actual CP support mass ≥selected rare scalar probability−o_p by expected deficit and Markov. Actual output cap deterministic exp(O(total ordinary μ+rare μ)) τ=exp(o(n))τ. Uniform arbitrary comparator σ_out high-eigenvalue trim and Bell effect rank support yield min lower ≥Pr[Y<2 ln d−c_ord] after slack,η↓0. No physical scalar history TP assumption.

Actual output on τ closeτ by squared-impurity HS lemma whole circuit, Σ ordinary n t p²=O((n/a)p)→0, rare Σ p²≤pmax μ→0; or triangle of finite stages. Hence δ_restart−δτ→0. Restore all removed initial idle/boundary final-row residual noise and deterministic carriers via diamond o, all distances same. Rare physical info transferred by OR/eigenmark coupling, ordinary c_j unchanged. This completes all-order finite β>1 candidate including partial matching.

## Status and limitations

This proof resolves leading rare orientation via purely analytical Choi reference whitening, not an extra physical filter or output op assumption. Noisy-spacer upper uses exact backward nonunital leakage and stable relative-uniform perturbation, not unjustified perturbation by o(1) in operator norm. All dynamic components are native independent exact design gates, fixed d,b, finitely many ordinary blocks, β>1 and arbitrary ultraweak arrays. No growing-stage, β≤1, critical polynomial resonance, fixed noise, actual-subchannel inclusion through deleted spacer/initial idle rows, historical priority or external verification. Primary Gour arXiv:2609.15004 comparison retained (ordinary nearby smoothers vs actual CP suborder different), BHH local gap, Mele/Dalzell scopes. Pending root independent audit of integrated theorem. AI-assisted research.

