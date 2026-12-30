# Complete operational smooth Choi spectrum at every entropy threshold

December 28. Consequence of root-audited arbitrary local CPTP ultraweak information-spectrum theorem. Extends the replacement cutoff to an entire operational approximation curve, equivalently diamond-smoothed channel max-relative divergence to the completely depolarizing channel. Distinguish approximation by CP trace-nonincreasing maps from the stronger requirement of an actual CP subchannel; the general upper here does NOT assert subchannel inclusion.

## Definition

For TP channel Φ on D=d^n system, normalized Choi J, q=D², define for h∈[0,ln q]

    L_Φ(h) = inf{ ||Φ−Ψ||_diamond :
                  Ψ CP, Ψ†(I)≤I, ||J_Ψ||∞≤e^(−h) }.

The diamond norm is full (not half), reference-complete; approximants may be subnormalized trace-nonincreasing CP maps. Ψ=0 allowed, so 0≤L≤1. The cap condition is exactly CP order Ψ≤_CP q e^-h Rτ by Choi criterion, so this is an operational smoothing of the channel max-relative divergence relative to depolarizing, at divergence budget ln q−h. No requirement Ψ≤_CP Φ in this definition.

## Theorem

Under all precise hypotheses of /agent_notes/R72_ARBITRARY_CPTP_ULTRAWEAK_INFORMATION_SPECTRUM_DEC28.md (arbitrary deterministic near-unitary local CPTP, p_max=n^-ω(1), exact local 2-design, constant edge coverage partial matching; K_n high-probability bound on local non-dominant Choi spectral draw count, m_n→∞, (K_n+1)ln n=o(m_n), m_n≤ln q), let I_full be independent local Choi eigenvalue self-information sum as defined there. For arbitrary deterministic target h_n∈[0,ln q],

    L_Φ(h_n) ≥ Pr[I_full≤h_n−m_n]−o_p(1),
    L_Φ(h_n) ≤ Pr[I_full<h_n+m_n]+o_p(1).

Thus if spectrum mass in [h_n−m_n,h_n+m_n] vanishes, L_Φ(h_n)=Pr[I_full<h_n]+o_p(1). This is an entire operational information-spectrum approximation law, not merely a replacement threshold. The theorem holds for sequences of target entropy levels, including macroscopic fractions and mesoscopic resolution, under same count-loss condition.

## Lower proof

Run prior arbitrary CPTP spectrum proof on grouped Bernoulli info I_B at working margin m=m_n/2 (full/grouped info coupling discrepancy o_p(m_n) established there). The favorable coarse occupancy/class patterns have scalar mass1−o, count≤K_n, surprise≤m/8; normalized physical CP pattern maps have effect I+o uniformly in expected op from prior nojump/effect proof.

Select favorable patterns containing a history I_B≤h_n−m. Such patterns cannot include tail class (its conditional info≥3lnq−S_P>h_n). Within each finite-width class pattern any history's info differs by≤K_n. Therefore all selected physical binary histories have scalar probability≥exp(−h_n+m−K_n), their number≤exp(h_n−m+K_n), and all individual canonical jump Kraus refinements multiply rank by at most (d²−1)^K_n. For any fixed gates let P project onto span of their Choi supports. Then rank P≤exp(h_n−m+C K_n), actual Choi mass Tr P J_Φ≥Pr[I_B≤h_n−m]−o_p as prior (selected pattern scalar mass and trace effects near1; CP remainder positive).

For any candidate Ψ with Choi cap e^-h_n,

    Tr P J_Ψ ≤ rank(P) e^-h_n ≤ exp(−m+C K_n)→0.
    ||Φ−Ψ||_diamond ≥ ||J_Φ−J_Ψ||_1
                      ≥ |Tr P(J_Φ−J_Ψ)|.

Uniform lower gives L≥heavy scalar mass−o_p. Unlike replacement lower, no comparator eigenvalue trimming needed since cap uniform over all candidates. Transfer I_full threshold via margin m_n.

## Upper proof

Use same favorable coarse patterns with binary info at working margin m=m_n/2. Select patterns containing high history I_B≥h_n+m. Exact pattern-surprise factor and finite-width log count give deterministic gain Σ g_i≥h_n+m/2 for each such favorable high pattern, as in prior cap proof with target h rather than lnq. If tail class selected, its one gain suffices since a_tail≥3lnq, S_P≤m/8, h≤lnq, m≤lnq. These patterns scalar mass s_high≥Pr[I_B≥h_n+m]−o.

For each selected pattern P, consider the nojump-free approximate CP map Φ_P^0 of prior proof. On prior uniform nojump/effect/output success and cap recursion success (probability1−o uniformly pattern), exact normalized physical pattern Ψ_P differs from Φ_P^0 in diamond o, both effect near I. Its normalized Choi cap obeys

    ||J_(Φ_P^0)||∞ ≤ (1+o)/q + (1+o)e^(−Σg_i)
                     ≤ (1+o) e^(−h_n),

uniformly since h_n≤lnq and Σg≥h_n+m/2. All o terms can be deterministic uniform by chosen estimates. Permit gate-dependent approximant: for each realized circuit, keep only selected patterns whose gate successes occur, let their scalar mass s_g. Expected lost mass s_high−s_g=o by uniform failure (no union over patterns), hence o_p. Set Ψ_0=Σ_kept w(P) Φ_P^0, CP. Its effect≤(1+o)s_g I≤(1+o)I and Choi cap≤(1+o)s_g e^-h_n≤(1+o)e^-h_n. Rescale Ψ=Ψ_0/(1+ε_n) with deterministic ε_n→0 chosen above both cap/effect excesses. Then Ψ trace-nonincreasing CP, cap exactly≤e^-h_n, rescale diamond cost o.

Actual selected CP subchannel C=Σ_kept w(P) Ψ_P differs from Ψ by o diamond on these successes, and C†(I)=s_g I+o because each normalized Ψ_P near TP. Actual remainder Φ−C CP (selection depends gates but all terms positive) has diamond norm ||I−C†I||≤1−s_g+o. Therefore

    L_Φ(h_n) ≤ ||Φ−Ψ||_diamond
               ≤ ||Φ−C||_diamond+||C−Ψ||_diamond
               ≤ 1−s_g+o
               ≤ Pr[I_B<h_n+m]+o_p.

Transfer physical I_full via working margin. Approximate Ψ uses nojump-free CP maps and is NOT necessarily CP subchannel of Φ; this is expressly allowed by definition and why no false ordering assertion.

## Ordinary polynomial stage smooth entropy

For ordinary polynomial homogeneous arbitrary CPTP fixed β>1 and entropy coefficient c0<2 ln d, the separate smooth Choi cap lemma in R72_POLYNOMIAL_ULTRARARE_ARBITRARY_CPTP_MIXED_SPECTRUM_DEC28.md provides an actual CP subchannel Ψ≤Φ diamond-close with cap exp[−(c0−δ)n] for every fixed δ>0. Converse low-count actual Choi support rank≤exp[(c0+δ)n] mass1−o implies any CP approximant cap exp[−(c0+2δ)n] has distance≥1−o by the above rank test. Thus operational smooth min-entropy exponent of ordinary stage equals c0 up to vanishing relative error, including the stronger subchannel upper. Above entropy ordinary channel is diamond-close Rτ and exponent saturation lnq/n. No statement of polynomial critical fluctuation window.

## Significance and scope

The same supplied spectrum controls not only complete loss to a replacement but the whole tradeoff of operational CP approximability at any Choi entropy cap, equivalent to CP budget relative to the depolarizing channel. This provides a concrete compositional quantity used in the mixed polynomial+ultrarare proof, without asserting full additive composition for all quantum channels. Prior root-audited spectrum hypotheses retained exactly; no external novelty/priority, arbitrary fixed-noise, or general CP-subchannel smoothing claim for ultraweak spectrum. AI-assisted research.


## Independent root written audit 01:36 UTC — PASS stated CP-TNI approximation scope
Heavy favorable patterns below arbitrary h≤lnq exclude tail class, finite-class width loss ≤K, physical history count≤exp(h−m+K), Kraus rank factor exp(O(K)); actual mass from normalized effect concentration. For any Choi capped CP-TNI candidate, same rank test gives full diamond lower by normalized Bell output; no arbitrary comparator trim needed. High patterns at h+m have total gain≥h+m/2, recursion baseline (1+o)/q≤(1+o)e^-h. For each realized circuit keep only good pattern gates, lost weighted mass expectation o uniformly (no simultaneous exponential union). Actual selected CP subchannel near approximate mixture in diamond and effect; rescale approximate by 1+o to TNI and exact cap. Actual remaining CP effect paid 1−s+o. This proves exact scalar info-spectrum tail L under anti-concentration, with full diamond (not half) and approximant not necessarily actual CP subchannel. Ordinary stage stronger actual CP subchannel clipping previously root audited. No external priority/formal claim.
