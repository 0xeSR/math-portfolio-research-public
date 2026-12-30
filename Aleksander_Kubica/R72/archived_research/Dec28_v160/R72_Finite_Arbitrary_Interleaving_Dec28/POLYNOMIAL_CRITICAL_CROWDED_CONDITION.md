# Corrected Clifford polynomial critical profile with sparse crowded events (β>5/2)

December 28. Companion to /agent_notes/R72_POLYNOMIAL_CLIFFORD_CRITICAL_DUPLICATE_ENTROPY_PROFILE_DEC28.md. Extends its exact corrected Gaussian/Poisson resonance profile from β>3 to every fixed β>5/2 (indeed explicit n³p=o(√(n a)) and n²p→0, which includes exact p=n^-5/2). Main replacement: condition scalar crowded EVENT SET at o(fluctuation-width) information cost, rather than require all events globally temporally isolated. All 1D uniform Clifford fixed-X and parity-compression hypotheses unchanged; no arbitrary CPTP/non-Clifford claim.

## 1. Crowded scalar patterns at negligible information cost

Keep p=n^-β, a=ln1/p, μ=n t p~c0 n/a, w=sqrt(n a), local duplicate window L0=C ln n, global fresh gap G=C n, L_sep=G+2L0+2 as prior. For physical Bernoulli history E define crowded set B(E) of occupied slots with another occupied slot of SAME history whose time difference ≤2 L_sep. Scalar expected count

    E |B(E)| ≤ C M n L_sep p² = O(n³p/a),

M=n t. For β>5/2, E|B| ln n=o(w). Choose deterministic B_n with E|B|/B_n→0 and B_n ln n=o(w) (if expected→0 choose any slow bound appropriate; explicit exists). Also no event in first L_sep rows with scalar probability1−o because n²p→0 (β>2), count≤C μ w.h.p. Define scalar coarse pattern P to be EXACT crowded set B(E), with additional restriction no early event and total count≤Cμ, |P|≤B_n. These deterministic scalar restrictions independent gate randomness, total probability1−o by Markov/Chernoff.

Number of possible P ≤Σ_{b≤B_n} binom(M,b)≤exp[O((B_n+1)ln n)]=exp(o(w)), since M polynomial fixed β. Let w_P actual scalar mass of that restricted pattern (sum probability over qualifying E with B(E)=P). Pick r_n=o(w) dominating log(#patterns) with r_n−log#patterns→∞. Discard patterns of surprise −ln w_P>r_n, missing scalar mass≤#patterns e^-r_n→0. For each retained P, normalize scalar conditional history law w(E)/w_P. Choose margin m_n with max(r_n,lnn)≪m_n≪w. All histories sharing pattern include identical crowded physical events P; every other event (“isolated remainder”) has time gap >2 L_sep from EVERY other event in its own history, including all of P. No assumption independent within conditional histories, only scalar law independent gate draws.

## 2. Local approximate compressed information for histories with duplicates

Global duplicate class localization G_loc, local multiplicities ℓ_(v,j), class parity compression probabilities v_g(S), entropy correction κ μ and uniform conditional CLT all unchanged from prior sections2–3; none required temporal isolation of physical histories. On G_loc every equality class time-span≤L0 and size≤O(lnn).

For a history E of count≤Cμ, possibly crowded duplicates, form graph on its occupied slots with edge if time distance≤L0 and their propagated Pauli labels equal, which can be computed from intervening gates entirely within local windows ±L0 of the events. Take connected components; choose deterministic representative for each ODD-cardinality component (even components cancel parity). Define local information proxy

    I_tilde(E,g)=a · (#odd components)+μ−Σ_(odd representatives e) ln ℓ_e.

This depends ONLY local gate windows around occupied E events, even when G_loc fails; arbitrary truncated graph definition then. On G_loc components exactly intersection of E with full duplicate label classes, so odd reps exactly true parity set. Uniform self-info expansion as earlier: −ln q_w=a−ln L_w+O(p Lmax), nojump log baseline μ+O(M p² Lmax), occupied corrections O(Cμ p Lmax)=o(1). Thus I_tilde=I_g(S(E))+o(1) uniformly count-good physical histories, without requiring all labels distinct or ignoring crowded duplicates.

For target h (lnq ordinary-only or lnq−kαn rare branch), within each retained scalar pattern P define subnormalized conditional light label mixture ν_(L,P) from histories with I_tilde≥h+m_n, set ZERO on G_loc^c. Let s_(g,P) actual mass, s_(loc,P) local mass without G_loc condition. Weighted sum Σ_good P w_P s_(g,P) approximates full conditional compressed tail Pr[I_g≥h+m|gates] up to scalar pattern discard o and local-o(1) boundary, so converges by previous CLT. No gate observations used to condition physical scalar patterns.

## 3. Pair collision within common crowded pattern

Fix E,F in SAME restricted P. They share all crowded slots P. Any event outside P is time-separated >2 L_sep from every P event and every other same-history event (by definition not crowded). Form union of occupied slots E∪F INCLUDING common ones, split clusters at time gaps>L_sep. A cluster touching any P event can contain ONLY P events, since every other event of E or F isolated from P. Such clusters may be arbitrarily long, but their relative Pauli aggregate is identically zero (all common). All other clusters length≤2 by sliding triple same-history separation; common non-P slot singleton zero; two noncommon events one E-only and one F-only.

Condition all local gate windows ±L0 of every occupied E/F event (thus local info proxies fixed, including crowded parity graph) and all cluster internal gate intervals (including long common-only cluster spans, harmless). Relative aggregate internal Pauli A_C for each cluster fixed up to global prefix conjugation, hence its identity status fixed. If some nonzero aggregate select latest; previous union cluster (common or not) separated by >L_sep, or start gap>L_sep by no early events. Conditioning all earlier gates through previous cluster end+L0 and local window before selected first event leaves ≥G CENTRAL fresh independent gate layers. No other local windows or internal spans intrude, since clusters distinct and windows extend only L0. Later aggregates zero regardless frames. Therefore one-point collision probability≤1/(q−1)+ε_n conditionally as prior; local light indicators fixed. Can drop G_loc event on this good-aggregate contribution to retain baseline.

If all relative aggregates zero, same shared crowded labels cancel, and every noncommon isolated pair has equal propagated label, so full parity sets S(E)=S(F), regardless possible crowded parity cancellations. On G_loc retained light I_g(S)≥h+m−o(1). Conditional parity probability given scalar P is ≤unconditional v_g(S)/w_P≤exp(−h−m+r_n+o(1)) for light sets, since w_P≥e^-r_n. Thus all-zero collision weight of retained conditional histories bounded by maximum such conditional parity probability times total mass≤that bound. No independence of conditional physical paths required.

Summing pair weights in conditional law gives uniformly each retained P

    E ||ν_(L,P)||²
      ≤ [1/(q−1)+ε_n] E s_(loc,P)²
          + exp(−h−m_n+r_n+o(1)).

Subtract E s_(g,P)²/q; difference in baseline only Pr[G_loc^c]/q, exactly as prior. For h=lnq, expected L1 distance of ν_(L,P) to s_(g,P)u→0 uniformly because m_n−r_n→∞. Average by scalar weights w_P and triangle to mix light parts across different patterns without cross-pattern collision calculation. Overall retained light mass equals weighted s_g as section2, CLT determines. For h=lnq−kαn with fixed rare count k, convolve each pattern's subnormalized ordinary light part with independent rare μ_k, previous rare collision lemma residual q b_k exp(−h−m+r_n)≤exp(−m+r_n+O_k ln n)→0, uniform. Again average patterns by triangle.

## 4. Result

Heavy lower unchanged: exact gate-dependent compressed parity probabilities, support rank≤e^(h−m), optional rare support multiplies e^(kαn+O1), uniform comparator trim. Ordinary compressed entropy H=M h(p)−μ κ_return+o_p(w), variance c0 w² and CLT unchanged. Thus exact corrected Gaussian ordinary window and macrorare hybrid resonance formula of prior theorem hold under weaker β>5/2, or explicit n³p=o(w), n²p→0. At uncorrected supplied entropy nominal resonance equality branch still tends loss1. The remaining range 1<β≤5/2 (when crowded-information cost may exceed Gaussian width) requires new local collision/conditioning mechanism; no claim. Historical priority unconfirmed; pending independent audit. AI-assisted research.

