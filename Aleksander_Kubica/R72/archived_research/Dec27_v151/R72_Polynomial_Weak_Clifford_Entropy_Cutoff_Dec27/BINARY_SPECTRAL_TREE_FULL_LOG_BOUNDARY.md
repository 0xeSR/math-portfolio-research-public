# Full arbitrary-CPTP entropy cutoff for general n²p=o(log n): binary spectral-tree smoothing

December 27. This removes the final fixed-log-power/slow-tail-steps restriction from MULTIBIN_SPECTRAL_TAIL_BOUNDARY and GROWING_TAIL_STEPS_BOUNDARY. Rather than replacing each low spectral part by scalar identity (additive loss per step), split each actual positive operator exactly into low/high clipped pieces of **half its cap each**, then propagate both pieces. Cap mass conserved as a binary tree; most cap weight accrues many high-tail exponent gains. Improved all-site pair martingale concentration permits polynomially many active bin weights at negligible total filtering error. All components analyzed, no generic product matrix independence assertion beyond conditional next-bin independence.

## Theorem

Fixed local dimension d>=2; even n sites; any connected graph with constant edge coverage and FULL perfect matching independent exact two-site unitary design layers as BOUNDED_COVERAGE_GRAPH_AND_QUDIT_EXTENSION. Homogeneous arbitrary local CPTP noise N_n after every layer/site, normalized Choi impurity p=1−λmax J_N, a=ln1/p. Assume
    a=o(n),    R=n²p=o(ln n).
If t p a→c∈(0,∞), c≠2ln d, all complete distances (minimum over arbitrary replacement, actual restart, τ-replacer) tend in probability to1 below2ln d and0 above. Exact leading entropy threshold t*=2ln d/S(J_N). This includes all fixed p=κ/n², any fixed logarithmic powers below1, and arbitrarily slow R/ln n→0. Arbitrary nonunital maps incl ordinary weak AD. No claim for R~ln n or larger, idle-site all-noise arbitrary CPTP, growing coverage, or general fixed noise. Historical priority unconfirmed.

## 1. Centered suffix input and parameters

As in MULTIBIN note Section1, ARBITRARY_CPTP_POLYNOMIAL_CENTERED_BETA_TWO Sections1–5 extend to R=o(ln n) simply bound spectral cluster geometric ratio sums by exp[O(k ln(2+R))]=exp(o(n)), since k=Θ(n/a) and a>=2ln n−O(ln ln n). All-complement entropy slack persists. Exact first-exit (x−1)(y−1) coefficient count-boundary cancellation and tail CP normalized Choi trace unaffected. Therefore above entropy suffix ℓ with ℓ p a→c>2ln d satisfies
    E||J_Λ−Λ(τ)⊗τ||_1<=exp(−Ω(S)),   S=n/a→∞,
and prior noncentered Choi error ->0 by same ratio expansion, so Λ(τ) approaches τ. Below threshold any-comparator complete lower from heavy rank and deterministic subexponential output cap already holds. All are root-audited base proofs plus explicit subexponential ratio change. No assumption truncated tail small in diamond (separate UNIFORM_OPERATIONAL_KRAUS_COUNT_TAIL note proves it, but not needed here).

For above entropy align actual suffix Λ and R_(Λ(τ)) Stinespring on Bell, positive witness M<=4I with Trτ M<=centered Choi trace norm, independent prefix. With probability1−o(1) over suffix,
    Trτ M <=exp(−c0 S)
for fixed c0>0 depending entropy slack. For any prefix Π, pointwise uniform complete bound ½||ΛΠ−R_(Λ(τ))||diamond<=||Π†M||op^(1/2) as before.

If a>3ln n along subsequence, R<n^-1→0, previous no-extra-log arbitrary CPTP theorem applies. For new proof assume a<=3ln n, hence a=Θ(ln n), S=Θ(n/ln n). Choose
    Lslow=ln S/[4(1+R)] ->∞,   m=ceil(n Lslow),
    λ=nm p <=(1/4)ln S+o(1),   w=nm p(1−p)^(nm−1)~λ e^-λ.
Set improved tolerance ε=n^-1/4 and number active mean h=(ln n)^2. Let B_bins=ceil(h/w), prefix T=B_bins m. All bin numbers finite integer, λ p→0, w<1/2 eventually. Then B_bins w~h→∞, B_bins w ε→0, total scalar jump volume b=nTp=B_bins λ~h e^λ<=polylog(n) S^1/4=o(S), T/t=o(1), log B_bins=O(ln n) (a<=3ln n, w not smaller than inverse polynomial up to log factors). Thus suffix ℓ=t−T retains entropy slack. Fresh moment mixing stretch L=C_bd n by bounded-coverage graph gap, minimal retained residue sample count j0=floor(m/L)−1>=c Lslow→∞. It may diverge arbitrarily slowly; no lower fixed log power assumed.

## 2. Sharper one-copy all-site pair martingale for canonical singleton split

Use direct canonical exactly-one jump CP bin split of CANONICAL_SINGLE_JUMP_PREFIX_NO_EXTRA_LOG Sections3–5, but improve its one-copy effect/output empirical concentration using site average, rather than simultaneous per-site estimates. No-jump uniform interaction-picture martingale unchanged: each pair factor deviation O(p), stopped matrix dilation Azuma exponent ε²/(nm p²)≈n^(3/2)/(R² Lslow)≫n since R=o(ln n), Lslow=O(ln n). Thus all bin nojump prefixes and all subinterval normalized products O(ε) close I with failure exp(−ω(n)), union polynomial B_bins fine. Scalar nojump amplitude a0^(nm)=1+O(nm p²)=1+o(ε). Exactly-one normalized Kraus path uniformly op-close to ideal conjugated normalized jump; removing tiny scalar jump components yields raw normalized traceless CP Tmap, as proved there. C_bin/w close raw in diamond and output-on-I op O(ε), provided raw effect/output average close I. This follows below with stronger ε.

For local traceless Hermitian H=Tmap†I−I or Tmap(I)−I (local normalized trace zero, norm O_d(1)), raw average difference (before final ideal conjugation) equals
    Z=(1/(nm)) Σ_{r=1}^m Σ_{i=1}^n V_r† H_i V_r,
where V_r=U_r...U_1 ideal FULL row prefix, H_i embedded at site i. In each row U_r product disjoint pair gates. For pair e=(i,j), H_i+H_j supported solely on e, commutes with every other same-row gate. Thus exactly
    V_r†(H_i+H_j)V_r
     = V_(r−1)† U_(r,e)† (H_i+H_j) U_(r,e) V_(r−1).
Reveal pair gates one by one in each row, conditioned all prior rows and already revealed same-row pairs. V_(r−1) known and independent current pair; expression does NOT depend on remaining same-row gates (they commute), nor previously revealed same-row pairs. Local exact1design averages pair H_i+H_j to its normalized trace scalar zero. Therefore each pair contribution divided by nm is Hermitian mean-zero martingale increment with op<=C/(nm), even under sequential sub-row conditioning. Total nm/2 increments. Scalar secant conditional mgf + Golden–Thompson trace iteration yields
    Pr[||Z||op>ε] <=2D exp(−c nm ε²),   D=d^n.
(variance proxy total increments*C²/(nm)²=O(1/(nm)); optimize θ proportional nm ε.) With ε=n^-1/4, exponent nm ε²≥n^(3/2)Lslow≫n. Union both H choices and all polynomial bins succeeds. Final ideal conjugation leaves norm. This is strictly stronger than fixed-site one-copy sampling variance O(1/m) and removes any dependence ε≥1/√Lslow.

Consequently all canonical bin splitting estimates hold with ε=n^-1/4: exactly-one subchannel C_bin effect E=C_bin†I≈w I, normalized C_bin/w(I)<= (1+Cε)I using actual Kraus op differences (not diamond-to-op on I). residual R_bin=Φ_bin−C_bin CP. Filter A_bin=C_bin∘sandwich(E^-1/2), B_bin=R_bin∘sandwich((I−E)^-1/2), exact CPTP maps, and actual convex mixture w A_bin+(1−w) B_bin differs bin by O(w ε) diamond. A_bin raw adjoint approximation O(ε) complete, output caps
    A_bin(I)<=(1+Cε)I,
    B_bin(I)<=exp(Cλ+C'w)I.
Bad bins fallback arbitrary CPTP; union failure exponentially tiny. Actual prefix close surrogate product of mixtures in expected diamond O(B_bins w ε)+o(1)=o(1).

Expand surrogate mixtures via independent activation indicators probability w per bin, independent gates, active count ~h. With probability→1 active count between h/2 and2h (variance≤mean). Conditional such pattern and all gate-good bins, define deterministic nonnegative logarithmic I-output caps ℓ_j per map: residual ℓ_j=Cλ+C'w, active ℓ_j=Cε (enlarge constants). Sum over all bins
    Lbudget=Σ ℓ_j <=C B_bins(λ+w)+2C h ε = O(b+h)=o(S).
Every forward product over ANY subpath sends I<=exp(sum corresponding ℓ_j)I by positivity. Backward adjoint preserves positivity/identity, contracts op, and multiplies normalized trace of any PSD input by at most exp(sum ℓ_j) by duality. The budget is GLOBAL; later many branch steps do not repeatedly pay entire o(S).

## 3. Exact binary clipping at one active bin, uniform in shrinking cap

Fix selected active bin and incoming PSD component X<=Rcap I independent bin gates, with Trτ X/Rcap<=e^-u, where Rcap>0 may be exponentially small in number of prior splits and u≥Ω(S). Raw active adjoint after factoring common ideal unitary has sample matrices X_(i,r)=Ad_(W_r) Tmap_i† Ad_(W_r†)(X) positive<=d Rcap I. As previous notes, fresh backward suffix stretches of L=C_bd n yield conditional mean <=μ I, μ<=C Rcap e^-u, because normalized traceless Choi Tmap† CP twirl ≤(1+δ)R0 and R0(X)≤const Trτ X I. No norm-independent additive error. For each fixed site and residue class mod L, discard first short suffix, j>=j0 samples.

Choose θ=u/(2d Rcap); although Rcap may shrink, θ d Rcap=u/2 independent cap. Conditional matrix mgf by scalar secant/Golden–Thompson normalized trace:
    E Trτ exp(θ Σ X_r) <= exp(j g),   g=μ(e^(θ d Rcap)−1)/(d Rcap)<=C'e^-u/2.
For residue average Y=(1/j)Σ X_r, split raw high H_res=Y 1_{Y>Rcap/4}. Its normalized trace obeys
    E Trτ H_res / Rcap
       <=d exp[−θ j Rcap/4+jg]
       <=exp(−c1 u j0)
for fixed c1>0 large n, since θ Rcap/4=u/(8d) and g exponentially tiny. Low raw part ≤Rcap/4 I. Weight all site/residue classes by sample counts (linear expectation, no independence across classes needed), restore discarded ≤L/m rows cost O(Rcap/j0) op. After common outer unitary raw_bin†X≤[1/4+O(1/j0)]Rcap I+H_raw, PSD H_raw with E Trτ H_raw/Rcap≤exp(−c1 u j0). Actual active A_bin close raw by complete norm O(ε) on own good event, so adjoint difference on X≤O(ε) Rcap op. For large n, 1/4+O(1/j0)+O(ε)<1/2. Thus Z=A_bin† X (actual CPTP adjoint) satisfies
    0<=Z<=Rcap I,   Z <= (Rcap/2)I + H_raw.
Now define EXACT clipping split of actual Z:
    X_low = min(Z,(Rcap/2)I) by spectral calculus,
    X_high = (Z−(Rcap/2)I)_+.
Then Z=X_low+X_high, BOTH PSD and BOTH op caps Rcap/2 (high cap because Z<=Rcap I). No scalar identity replacement of low part. Trace bounds:
- Low: Trτ X_low≤Trτ Z≤e^{ℓ_active} Trτ X by active output cap, so relative to half cap,
      Trτ X_low/(Rcap/2) <=exp[−u+ℓ_active+ln2].
  Relative exponent loses only ℓ_active+ln2, independent shrinking cap.
- High: variational trace positive part ≤Trτ H_raw as Z−(Rcap/2)I<=H_raw. Thus conditional on input, own good-event joint probability that high relative trace exceeds exp(−c2 u j0) <=exp(−c2 u j0), for fixed smaller c2>0, by Markov and half-cap factor2, uniform Rcap. Chosen bin own bad gate event separately tiny; do not condition mgf on that success. High exponent multiplies by c2 j0, regardless Rcap.

These exact cap and trace estimates are the mechanism: every split partitions cap mass in half while high branch greatly improves relative trace, low branch keeps trace small. Both pieces propagated.

## 4. Growing binary tree of spectral components

Choose integer
    r=ceil[16 ln(a+e)/ln j0 + ln ln ln(n+e^e^e)].
For large n j0>1, r→∞ and r=O(ln ln n) since a=Θ(ln n); extra slowly growing term assures r→∞ even if j0 is fixed log power. Active count≥h/2≫r w.h.p. Select any r active bins in backward order by activation pattern alone. Condition on fixed pattern and all outside gate histories; chosen bins' independent gates revealed sequentially in backward order. On outside-good event (failure global small), all outside cap bounds hold. Initial witness M after outside adjoints before first chosen bin is PSD cap4 and relative trace exponent >=c0 S−o(S). We will follow exact decomposition of its subsequent actual surrogate adjoint outputs into positive components.

At each chosen bin, apply its actual A_bin† to EVERY incoming component (linearity), then split each Z as Section3 into low/high pieces. Between chosen bins all outside CPTP adjoints propagate each component (linearity), contract cap and spend trace loss equal sum of their ℓ_j. Thus after i chosen bins there are 2^i indexed components, each assigned deterministic cap 4/2^i (zero allowed), sum equals actual adjoint witness along that partial sequence. Assigned cap sum exactly4 at every step (may overestimate actual norms). For each branch, high-step count H and relative exponent u propagate:
    low step u -> >=u−(ℓ_active+ln2);
    high step u -> >=c2 j0 u except small failure;
    outside segment u -> >=u−Σ_segment ℓ_j.
Total possible additive losses over entire branch <=Δbudget=Lbudget+r ln2=o(S), since r=O(loglogn). All high multipliers Cj=c2 j0≥1 eventually. Starting exponent c0 S (factor cap4 makes only favorable constant), induction gives at any stage with H high steps
    u >= (Cj)^H (c0 S−Δ_used),
where Δ_used cumulative additive losses, because subtracting later loss ℓ costs no more than subtracting (Cj)^H ℓ. This ensures every component at every stage has u>=c0 S/2 for large n, so high-tail mgf valid uniformly. No repeated multiplication of entire outside o(S) at each step; budget accounts each map once along a branch.

Independence: before chosen bin i, all incoming components depend only suffix witness, previously revealed later chosen bins, and outside gates (all independent current bin draws). Thus conditional high-tail failure bound Section3 holds for each component. Union over at most r 2^r components/steps gives failure ≤r 2^r exp(−Ω(S j0)) + polynomial bin-good failures ->0, since 2^r=exp(O(loglogn))=polylog(n), S=Θ(n/logn), j0→∞. Own bin-good events not conditioned prematurely; event selected bin bad paid separately. Hence jointly all branch trace exponents satisfy induction w.h.p. over selected gates, uniformly conditioned outside pattern/histories good. Final outside adjoints spent remaining trace budget and contract cap.

After r splits, each component cap R_r=4/2^r. Partition branch indices into poor (H<r/4) and good (H>=r/4). Poor component op sum <=sum assigned cap across those indices
    <=4 Pr[Bin(r,1/2)<r/4] ->0
by ordinary binomial Chernoff since r→∞. This is deterministic combinatorics of equal cap weights; branch index is algebraic spectral decomposition, NOT physical randomized noise indicator. Good components have relative trace exponent
    u >=(Cj)^(r/4) c0 S/2.
For large n Cj>=sqrt(j0) since j0→∞. Choice r>=16 ln(a+e)/ln j0 gives (Cj)^(r/4)>=j0^(r/8)>=(a+e)^2, so u>=Ω(S a²)=Ω(n a)≫n. Deterministic op bound of PSD component ≤D Trτ component ≤D R_r exp(−u). Sum good over <=2^r components, using total caps≤4, gives
    <=4 exp(n ln d−Ω(n a)) ->0.
Thus actual conditional surrogate prefix adjoint witness op→0 in probability on suffix-good, without final max Chernoff, for arbitrarily slow j0→∞. Exact sum of all components equals original actual adjoint witness, so no approximation besides bin surrogate. Bounded norm<=4 for entire conditional CPTP path converts probability to expectation. For each fixed gate realization, averaged surrogate channel op norm≤average conditional path norms by convexity. Therefore same expected smallness for full surrogate channel; transfer to actual prefix via expected diamond approximation O(hε)+o(1). This uses event probabilities over activation pattern and gates, no claim conditional on pattern chosen after gates.

## 5. Complete-cutoff conclusion

Take expectation over suffix witness and pay suffix-good failure≤4. Uhlmann pointwise complete bound and Jensen yield actual half diamond to R_(Λ(τ))→0 in expectation and probability above entropy. Evaluating τ obtains actual restart Φ(τ) close Λ(τ), hence actual-restart half diamond→0; min distance≤same. Noncentered Choi output closeness from Section1 gives Λ(τ)→τ, thus τ-replacer upper too. Below entropy uniform arbitrary-comparator lower via heavy support rank and subexponential output cap, hence all distances→1. S(J)=p(a+O_d(1)), leading t*=2ln d/S(J_N). Dominant carrier final unitary preserves τ and bijects comparators, full graph/local dimension scope as prior.

No need uniform operational count tail theorem here (kept separate, although valid); no atypical conditional CP map treated as CPTP in suffix; no final dimension penalty on Choi. The new binary spectral tree removes additive scalar-loss and fixed r limitations, all-site pair concentration removes cumulative filtering error despite r growing arbitrarily relative j0. R=o(ln n) essential for Jslow→∞ with singleton bins available in negligible prefix; no R proportional ln n claim. Root audit pending for this new extension, historical priority unconfirmed. AI-assisted mathematical research.
