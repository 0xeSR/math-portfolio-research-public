# Full arbitrary-CPTP entropy cutoff at every fixed p=κ/n², and logarithmic powers beyond

December 27. This resolves the remaining fixed-κ nonunital full-diamond boundary in the previous CANONICAL_SINGLE_JUMP_PREFIX_NO_EXTRA_LOG note. Instead of demanding one active bin contract the worst eigenvalue, use its matrix trace-exponential estimate to peel a small scalar low-spectrum part and leave a high-spectrum positive tail with exponentially smaller normalized trace; another independent active bin smooths that tail. Iterating finitely many tail bins extends to any fixed logarithmic power below1.

## Theorem

Fixed local dimension d>=2, even n sites, connected graph with constant edge coverage and FULL perfect matching independent exact two-site design layers as BOUNDED_COVERAGE_GRAPH_AND_QUDIT_EXTENSION. Arbitrary homogeneous local CPTP noise N_n (including nonunital, extremal weak AD). Put p=1−λmax normalized Choi, a=ln1/p. Assume a=o(n) and
    n² p = O((ln n)^γ) for some fixed 0<=γ<1.
If t p a→c∈(0,∞), c≠2ln d, all complete distances (minimum over arbitrary replacement, actual restart, τ-replacer) tend in probability to 1 below2ln d and 0 above. Exact leading entropy cutoff t*=2ln d/S(J_N). Includes p=κ/n² for EVERY fixed κ>0, with no restriction relating κ to entropy slack, and p=(ln n)^γ/n² for any fixed γ<1. Root-audited β>2 and no-extra-log results subsumed in prior regime. No claim for n²p comparable ln n, general o(ln n) without fixed-power margin (see Section7), or weaker noise/idle sites/correlated gates.

All proof ingredients except tail splitting are in previous centered covariance and canonical singleton bin notes; exact references and notation kept below. Historical priority remains unconfirmed.

## 1. Centered Choi bound throughout logarithmic-power boundary

For above-entropy suffix depth ℓ with ℓ p a→c>2ln d, ARBITRARY_CPTP_POLYNOMIAL_CENTERED_BETA_TWO Sections1–5 established
    E||J_Λ−Λ(τ)⊗τ||_1 <= exp(−Ω(n/a)).
The only use there of n² p→0 is in spectral cluster geometric sums of ratios O(k n/ℓ)=O(n²p), k=Θ(n/a). Bound each geometric sum of up to O(k) terms by exp[O(k ln(2+n²p))] instead of absolute constant. Under n²p=O(log^γ n) this is exp(o(n)): a>=2ln n−O(ln ln n), k ln(2+n²p)=o(n). All exponent slack above entropy persists. In particular all-complement signed good/defect energy after q scaling still exp(−Ωn); exact first-exit (x−1)(y−1) generating boundary cancellation unaffected, Mloc p²=Θ((n/a)p)→0; atypical CP Choi trace binomial tail exp(−Ω(n/a)) unaffected. Thus centered bound holds as stated throughout new regime. Likewise prior noncentered Choi error ->0 (same cluster ratio adjustment in ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO); suffix output Λ(τ) close τ in expected trace. Lower uniform arbitrary comparator below entropy via heavy Kraus rank and deterministic subexponential output cap unchanged (no n²p assumption needed beyond p→0,a=o(n)).

Align ACTUAL suffix Λ to R_(Λ(τ)) on normalized Bell using Uhlmann, positive witness M<=4I with Trτ M<=centered Choi trace error, independent prefix. On suffix-good event probability1−o(1), Trτ M<=exp(−c0 S), S=n/a, c0>0 fixed entropy slack. Pointwise complete bound after any prefix Π:
    ½||ΛΠ−R_(Λ(τ))||diamond <=||Π† M||op^(1/2).
Need operator smoothing in o(t) physical prefix. No atypical Kraus tail discarded in diamond.

## 2. Long bins and direct canonical CPTP split

If a>3ln n along a subsequence, then n²p<n^-1→0, already covered by previous no-extra-log theorem; can use it on that subsequence. Thus for new proof assume a<=3ln n, so a=Θ(ln n), S=Θ(n/ln n). Write R=n²p. Choose
    Lslow = ln S/[4(1+R)],  m=ceil(n Lslow).
Then Lslow→∞ and Lslow>=c (ln n)^(1−γ), ≤O(ln n). Bin scalar λ=nmp≈R Lslow<= (1/4)ln S+o(1). Exactly-one canonical count scalar weight w=(nm)p(1−p)^(nm−1)~λ e^-λ. Let ε=Lslow^-1/4, h=Lslow^1/8, B_bins=ceil(h/w), T=B_bins m. Then B_bins w~h→∞, B_bins w ε→0, total scalar jump volume b=nTp=B_bins λ~h e^λ<=polylog(n) S^1/4=o(S), so T/t=o(1). Suffix ℓ=t−T preserves above entropy slack. log B_bins=O(ln n), since a<=3ln n and λ≤O(ln n), hence union polynomial bins fine.

Apply exact direct canonical singleton split proof in CANONICAL_SINGLE_JUMP_PREFIX_NO_EXTRA_LOG Sections3–5 with these parameters. Its martingale bounds need m ε²≫n and ε²/(nm p²)≫n, both hold: m ε²≈n Lslow^1/2≫n; nm p²≈R² Lslow/n²≤polylog(n)/n², so latter ≫n. Uniform no-jump interaction-picture products via stopped dilation Azuma and one-copy effect averages are good on all bins w.h.p. For each bin actual channel Φ_bin, exactly-one physical canonical jump CP part C_bin, residual R_bin, effect E=C_bin†I satisfies E/w≈I, C_bin/w(I)<= (1+Cε)I. Filter into exact CPTP maps A_bin=C_bin∘sandwich(E^-1/2), B_bin=R_bin∘sandwich((I−E)^-1/2), approximate bin by w A_bin+(1−w) B_bin at diamond error O(wε). A_bin close O(ε) diamond to raw_bin average of normalized traceless jump Tmap over all site/time ideal conjugates. Raw-to-I cap verified by Kraus op in preceding note, not generic diamond scaling. On good bins
    A_bin(I)<= (1+Cε)I,
    B_bin(I)<=exp(Cλ+C'w)I.
Fallback arbitrary CPTP maps on bad gates, pay total gate failure probability. Actual prefix close product of mixtures in expected diamond O(B_bins w ε)+o(1)=o(1).

Expand mixtures via independent Bernoulli active indicators with weight w per bin, count mean~h; with probability→1 at least any prescribed FIXED number of active bins, and <=2h active. Conditional any such pattern and good outside bins, every partial forward product has I-output cap
    <=exp[C B_bins(λ+w)+C hε]I = exp[O(b+h)]I = exp[o(S)] I.
Therefore backward propagation of any positive witness through outside CPTP adjoints keeps op norm (unital adjoint) and amplifies normalized trace by at most exp(o(S)), uniformly all subpaths/patterns. Scalar identity preserved EXACTLY on all surrogate adjoints. This is vital for tail decomposition.

## 3. One active bin upgrades trace exponent instead of operator norm

Let X positive<=Rcap I, Rcap=4, independent chosen active bin gates, with Trτ X<=exp(−u) where u≥c S→∞. Outside conditioned nonunitary maps may have amplified trace by exp(o(S)); incorporate this into u bound. For raw_bin adjoint on X, factor out common ideal V_full† as in previous proof, leaving average over site i and row r of
    X_(i,r)=Ad_(W_r) Tmap_i† Ad_(W_r†)(X),
where W_r ideal suffix within bin after r-th row. Each PSD sample <=d Rcap I. For each fixed site and backward residue class mod L=C_bd n (fresh 2-moment mixing gap), discard first if suffix length<L. Successive retained row suffixes differ by L fresh independent layers. Conditional mean CP twirl upper (traceless normalized Choi Tmap†) gives
    E[X_(i,r)|previous later gates] <= μ I,   μ<=C Trτ X<=C e^-u.
This uses BHH constant moment-gap from graph note, relative Choi op q^-2, CP upper (1+δ)R0; multiplicative trace mean, no additive dimension-sized error. Raw sample orientation/outer ideal factor exactly as previous nonunital prefix proof. Let j0=floor(m/L)−1≥c Lslow→∞, every retained residue sample count j>=j0.

Set θ=u/(2 d Rcap), so θ d Rcap=u/2. Conditional scalar secant and matrix Golden–Thompson trace mgf (with NORMALIZED trace) yield for each residue sum S_j:
    E Tr_τ exp(θ S_j) <= exp(j g),   g=μ(e^(θ d Rcap)−1)/(d Rcap)<=C'e^(−u/2).
This is same concentration computation as prior max-norm estimate, but do NOT multiply by D. For residue average Y=S_j/j and threshold α=j0^-1/2, let H_res=Y 1_{Y>α} (spectral projection). It is PSD<=d Rcap, and
    E Tr_τ H_res <= d Rcap e^(−θ j α) E Tr_τ exp(θ S_j)
                <= d Rcap exp[−Ω(u j0 α)],
since θ α≫g for our u≥c n/logn and j0≤O(logn). Low part Y−H_res between0 and α I. All bounds uniform site/residue, with conditional prior input X; no independence between residues/sites needed.

Weighted average all sites/residues by their counts, restore discarded ≤L/m row fraction as op bound dRcap L/m. After common ideal outer conjugation, raw_bin†X ≤(α+C/j0)I+H_raw, H_raw PSD with expected normalized trace≤exp(−c1 u j0 α), constant c1>0 (conditional input). On chosen bin's own good event, A_bin vs raw_bin diamond error O(ε), thus adjoint difference op≤O(ε)||X||≤Cε. Set
    α'=α+C/j0+Cε ->0.
Then actual CPTP active adjoint Z=A_bin†X satisfies Z≤α'I+H_raw. Define ACTUAL high tail
    H_act=(Z−α'I)_+.
Because Z positive and op≤Rcap by CPTP, H_act positive op≤Rcap, no cap growth. Variational trace gives Trτ H_act<=Trτ H_raw: for any spectral effect P, Tr P(Z−α'I)≤Tr P H_raw≤Tr H_raw; maximize over 0<=P<=I. Thus
    Z<=α'I+H_act,
and on good event, probability Trτ H_act>exp(−(c1/2)u j0 α) ≤exp(−(c1/2)u j0 α), by Markov on raw tail trace expectation (up to enlarge constants/strict inequalities). Chosen-bin bad gate event separately tiny, no conditioning actual mgf on own success. This is the new tail exponent gain. We do not assert Z itself small in operator norm after this first bin; a few high eigenvalues may remain.

## 4. Iterate tail gains through finitely many independent active bins

Choose integer r≥1 such that
    (1−γ)(1+r/2)>1.
For fixed κ (γ=0) r=1 suffices. Active count≥r+1 w.h.p. Select r+1 active bins in backward order by pattern alone. Condition all outside gate histories and pattern, reveal chosen bins in this backward order, so each incoming X independent of chosen bin's gates. Outside maps adjoints unital and contract op, scalar low part remains unchanged. Their overall normalized trace amplification bound exp(o(S)) from Section2 holds on good outside gates, and on chosen-bin own successes (for later tail propagation). Thus if initial M' trace<=exp(−c0 S+o(S)), set u_0=c0 S/2. After first selected tail step, decompose A† M' ≤α'I+H_act, tail cap4 and trace≤exp(−Ω(u_0 sqrt(j0))) w.h.p. Propagate ONLY positive tail through intervening actual surrogate adjoints, leaving scalar part α'I. Outside trace amplification exp(o(S)) is negligible versus improved exponent u_0 sqrt(j0)≫S. After adjusting constants choose deterministic
    u_1=c_* u_0 sqrt(j0)
for fixed small c_*>0 as valid lower exponent before next selected bin. Repeat r times with
    u_i=(c_* sqrt(j0))^i u_0.
Each tail step cap remains4 by defining actual tail (not raw tail), failure probability≤exp(−Ω(u_{i−1}sqrt(j0))) plus bin-good failure. Finite union→0. After r steps and intervening outside maps, incoming witness to last selected bin dominated by
    r α' I + X_r,    0<=X_r<=4I,   Trτ X_r<=exp(−u_r)
with probability→1. Tail ops measurable from previously revealed gates; independence of next bin exact. Outside trace cap used uniformly exp(o(S)), can subtract it at every stage with fixed r because u_i≥Ω(S sqrt j0). No need repeated global activation scalar Kraus probabilities.

## 5. Final active bin operator smoothing

For last selected bin apply ordinary large-θ MAX eigenvalue Chernoff to X_r with u=u_r. Same conditional mean and sample bound, θ=u_r/(8d), g≤C e^-u_r/2. Markov on unnormalized trace at threshold 2g/θ+C n/(θ j) gives failure exp(−Ωn) because D=d^n, independent of u_r,j as mean term retained. Union all sites/residues, restore discarded O(1/j0), raw-to-active correction O(ε); final tail op tends0 if
    n/(u_r j0) = O(a/j0^(1+r/2)) ->0.
Here j0>=c (ln n)^(1−γ), a=Θ(ln n), strict r condition ensures. Scalar residual rα'→0 (r fixed). Subsequent adjoints contract op, so surrogate prefix applied M has op→0 in probability over gate/pattern choices. All norms <=4 for actual surrogate conditional CPTP prefix; expectation→0 by boundedness. For each fixed gate realization surrogate averaged adjoint norm bounded by average over independent activation patterns of conditional norm via convexity; hence expected op of surrogate channel→0. Actual prefix diamond-close in expectation, adjoint op difference on M≤4 diamond, so E||Π†M||→0 on suffix-good. Pay suffix failure separately; Uhlmann complete bound yields E half diamond to R_(Λ(τ))→0 and in probability. Evaluating τ gives actual restart comparator triangle, min distance≤same; suffix output near τ from Section1 yields τ-replacer upper. Lower uniform earlier. This establishes theorem.

## 6. Why fixed-κ no longer tied to entropy slack

At p=κ/n², Lslow=(ln S)/(4(1+κ)) ∼const_κ ln n, so j0~const_κ ln n. A single max-norm bin had additive factor ∝κ/slack times Rcap, which could exceed1. Tail-first estimate gives u_1~S√(ln n), so final max penalty ~1/√(ln n) times fixed κ/slack constants, vanishing for EVERY fixed κ and every fixed positive slack. Prefix bin count grows as h e^λ with λ≤(1/4)ln S, hence negligible depth regardless κ. Exactly two selected active bins suffice. No assumption coherent errors or unitality.

## 7. Limits and potential further refinement

For general R=o(ln n) with no fixed power margin, Lslow=ln S/[4(1+R)] still→∞, but may diverge arbitrarily slowly. Required tail steps roughly ln a/ln j0 could then grow; proof above relies on enough active bins (h=Lslow^1/8) and total scalar residual rα'→0, total splitting error hε→0. We do NOT claim full general o(ln n) nonunital regime without additional quantitative condition. Fixed logarithmic power γ<1 ensures finite r and all bounds. Unital full general o(ln n) already proved separately. Prior comparisons Mele v2 complete weak-noise bound, Dalzell measured-white-noise, BHH moment gap as earlier. New tail-splitting operational upgrade rigorously distinct from one-bin cap concentration. Historical priority unconfirmed; no general fixed-noise or β<2 claim. AI-assisted research.
