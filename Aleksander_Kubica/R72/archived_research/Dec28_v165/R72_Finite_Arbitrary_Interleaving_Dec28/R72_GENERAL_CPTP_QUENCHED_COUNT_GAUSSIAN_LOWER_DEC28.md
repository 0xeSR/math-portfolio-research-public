# Universal quenched count concentration and canonical Gaussian converse through beta=2

Candidate independent lower-bound extension, no complete upper beyond prior small-coefficient endpoint. Model same arbitrary homogeneous local CPTP N_n, normalized Choi impurity p, arbitrary relative jump eigenweights (no floor), fixed d, stationary independent exact2design full brickwork. Assume a=ln1/p=Theta(ln n) and
   n² p = o(a^(3/2)).
This includes p=c/n² for ANY fixed c>0 and slowly stronger polylog factors, as well as all beta>2. Canonical n-dependent ideal Gram correction kappa_n from polar-adjusted projected traceless modes as prior. At tuning M[H(J_N)-p kappa_n]=lnq+z w+o(w), all best/restart/tau half diamond distances have liminf in circuit probability >=Phi(-z/sqrt(2ln d)). No matching upper at arbitrary c, no historical claim. Key new mechanism quenched actual raw count law via shared-gate TWO-HISTORY POVM covariance O(Mp²), avoiding per-block effect count coupling or sparse pair outer clusters entirely.

## 1. Exact annealed and concentrated quenched raw fault counts

Canonical normalized dominant Kraus polar removed P=I+O(p), jump normalized B_b, scalar weights 1-p,p r_b. Local RAW count-bit instrument groups noevent versus any jump (not type labels). Its effects are
   E_0=(1-p)P²=I-p F, E_1=p F,
   F=sum r_b B_b†B_b, tr_norm F=1, 0<=F<=d I,
by TP. Thus expected scalar count-bit probabilities (normalized trace) 1-p,p exactly, even though actual conditioned input probabilities may differ.

For a two-site pair, raw flag e=(e1,e2)∈{0,1}², effect E_e=E_e1⊗E_e2, scalar w_e=(1-p)^(2-|e|) p^|e|. Write E_e=w_e I+Delta_e, normalized trace Delta=0. Uniform sum_e||Delta_e||∞=O(p): |e|0 tensor I-pF close I and scalar, oneevent norm O(p), twoevent O(p²), fixed d. Fresh pair ideal U exact1design gives E_U U†E_e U=w_e I. Across independent pair gates in a full matching, tensor averaged raw flag POVM scalar product on full system, so single actual site's raw flag sequence ANNEALED over gates is exactly independent Bernoulli p per site/time, conditional any prior state/history (fresh current gate row independent past). Hence total raw count annealed exactly Bin(M,p).

Now sample TWO independent actual Kraus branch histories conditional SAME full gate realization (e.g. both input maximally entangled probes with references). Equivalently forward couple two systems through shared random gate draws, independent actual instrument outcomes conditional states/gates; after averaging past gates and outcomes there may be correlations, but uniform joint measurement bound below applies any joint system state. For a single fresh pair gate shared by both, averaged joint flag POVM effect:
   E_U[(U† E_e U)⊗(U† E_f U)]
    = w_e w_f I + E_U[(U† Delta_e U)⊗(U† Delta_f U)].
Linear terms vanish exactly by firstdesign. Sum over e,f of op norms of differences from scalar effects ≤(sum_e||Delta_e||)^2=O(p²). This gives O(p²) diamond norm of pair joint measurement channel vs scalar independent outcome replacer (classical output measurement; each effect functional completely bounded trace norm equals effect op norm, triangle). Pair gates independent and disjoint, so global averaged joint flag POVM tensor over pairs; telescoping TP measurement channels yields O(np²) diamond/TV difference from two independent global scalar flag sets, uniformly ANY joint prior state including entangled across copies/sites/references. Current gate draws independent past gates and complete raw branch outcomes, so this uniform conditional row joint flag TV bound can be iterated over rows by sequential coupling or chain total variation:
   TV(annealed joint two raw flag sequences, independent Bernoulli sequences) <=C M p².
One may condition on complete past states/outcomes, average fresh gates for current flag law, then coarsen conditioning to past flags; uniform error remains. No conditional input independence assumption needed. This is about actual raw flag distributions, not synthetic.

For any deterministic total-count event A_n, let f_g=Pr_actual[K∈A_n | complete gates g]. Since the two sampled histories are independent conditional g,
   E_g f_g=BinProb(A_n) exactly,
   E_g f_g²=E_annealed_joint 1_(K1∈A)1_(K2∈A)=BinProb(A_n)^2+O(Mp²).
Thus Var_g f_g=O(Mp²)=o1 here (mu~n/a, Mp²=mu p→0). Applies arbitrary n-dependent count threshold sets. Conditional on circuit, actual K has same binomial CDF asymptotically in probability at CLT scaling:
   (K-mu)/sqrt(mu) ⇒ N(0,1)
in gate probability, each fixed threshold, because Bin(M,p) CLT. This is a rigorous quenched count CLT from shared-randomness concentration, not just annealed. Coarse count law unchanged by any exact block Kraus rotation within fixed count sectors (sum CP count map unchanged, so sequence of block counts and total count conditional full g same). We'll use only onefault sector rotations. 

## 2. Same-label global matched actual/synthetic comparison

Use prior root-audited global Stinespring matching: project/orthonormalize actual normalized jumps B_b onto traceless ideal Bhat_b, uniform O_d(p). Synthetic raw local family sqrt(1-p)I, sqrt(p r_b) Bhat_b, not necessarily TP. Local matched cross c_loc=(1-p)tr P+p sum r_b tr(B_b†Bhat_b)=1+O(p²) complex. Actual/synthetic local total normalized HS mass1. Shared exact1design row averages cross effect scalar; backward recursion gives globally over all matched raw histories for any core:
   E sum_h ||K_h-Ktilde_h||₂,tr²=O(Mp²),
actual mass1 pointwise, synthetic mass expectation1. Applying SAME gate-dependent global environment unitary preserves all these pointwise HS sums. Also for any gate-dependent event/subset of matched label histories,
   E |sum_event ||K_h||₂² - sum_event ||Ktilde_h||₂²| <=O(sqrt(Mp²)),
by sum absolute norm-square differences ≤sqrt(D_g)(sqrt(X_g)+sqrt(Y_g)), expectation Cauchy. Thus actual joint event probability averaged over gates transfers from synthetic positive mass measure (which may not normalize at each fixed g but has total annealed mass1). No synthetic TP claim.

Partition into complete even MICROblocks L~sqrt n, m=nL, residual <L rows. mp=Theta((n²p)/sqrt n)=o1 under hypothesis. In each complete block rotate ACTUAL and synthetic onefault Kraus families by SAME unitary diagonalizing IDEAL weighted singlefault Gram Ghat (raw normalized synthetic Bhat insertion vectors, weight sqrt r). Rotation only within count1, leaves other count sectors unchanged. Common first ideal row right factor cancels from Gram, rotation/mode weights independent first row. Synthetic noevent normalized HS mass lambda0=(1-p)^m, onefault modes lambda_i=w1 gamma_i (w1=p(1-p)^(m-1), gamma eigs), multi actual synthetic branch normalized HS masses can differ from scalar raw weights; no normalization assumption needed. Zero ideal gamma mode synthetic operator zero; actual corresponding branch may nonzero but any history containing such a mode has zero synthetic vector; total actual such mass averaged ≤O(sqrt(Mp²)), by global label comparison (conditioned circuit mass o_p via Markov).

## 3. Assigned grouped scalar history information, no relative weight floor

For LOWER ONLY no crowd conditioning, no same-history temporal isolation or outer pair regularity needed. Assign scalar grouped weights per block:
- noevent lambda0=(1-p)^m;
- onefault modal label i, lambda_i=w1 gamma_i (ideal);
- any multi-fault exact raw LOCATION subset of k slots>=2 (ignore raw types), scalar weight p^k(1-p)^(m-k).
These sum1 exactly per block (Tr Ghat=m, onefault total m w1), hence product over blocks sums1. Actual branch groups after rotation: onefault mode one Kraus vector, multi raw location group includes all type labels physically, noevent one. Group count k predetermined; rotation preserves each count-sector instrument. Define grouped assigned I=-ln product scalar group weight, on actual branch outcomes (zero modes info infinite ignored). For core total raw count K and Z=sum over onefault rotated mode ln gamma:
   I=I_raw(K)-Z, I_raw(K)=K a-(M_core-K)ln(1-p).
No raw -ln r_b appears because multi types omitted from scalar group label; their rank multiplicity charged Section5. Thus works arbitrary relative weights, no floor. Residual physically retained later, omit information O(nLpa)=o(w).

Actual quenched conditional K CLT from Section1 holds core, same after rotations. Need Z conditional concentration. Under synthetic ANNEALED positive mass measure on full gates+matched labels (total1), Z is exact independent sum over complete blocks: multiply onefault rotated branch by Fourier factor gamma_i^(iu), other branches factor1 (zero modes omitted as zero). For each block weighted effect before first ideal row independent that row; average fresh exact1design full matching scalarizes to normalized trace. Backward recursion over independent blocks factors characteristic function. Each block scalar law has weight w1 gamma_i for given onefault mode (averaged over internal gates), Z=0 for others with total averaged weight 1-m w1 (because overall synthetic block expected HS mass1 by raw matched first-design, onefault exact). Thus
   E_syn Z =N_blocks w1 ETr Ghat lnGhat,
   Var_syn Z <=N_blocks w1 ETr Ghat ln²Ghat=O(mu).
Weighted ideal Gram uniform rates (root-audited no-floor addendum):
   m^-1 ETr Ghat lnGhat=kappa_n-H(r)+O(log n/sqrt n),
   ETr Ghat ln²Ghat=O(m).
Hence
   E_syn Z=mu(kappa_n-H(r))+o(w).
Errors: finite Gram rate mu log n/sqrt n=O(sqrt n)=o(w); onefault factor w1/p=1+O(mp), correction loss O(mu mp); under n²p=o(a^1.5),
   mu mp=Theta((n²p) sqrt n/a)=o(sqrt(n a))=o(w).
Residual mu count O(mp), negligible. H(r) uniformly ≤ln(d²−1), kappa bounded, no r_min. Annealed synthetic Chebyshev Var/w²=O(1/a²)→0. Transfer event |Z−mu(kappa−H(r))|>eta w via label comparison Section2 to actual annealed bad mass o1; conditional Markov over gates gives ACTUAL conditional probability bad→0 in gate probability. Zero gamma modes actual negligible as noted. This is not claiming actual Z law independent conditional gates; concentration enough. 

Combine actual quenched raw count CLT and actual conditional Z concentration by CDF sandwich. Tuned mean:
  M[h(p)+pH(r)-p kappa_n]=M h(p)-mu(kappa_n-H(r))=lnq+z w+o(w).
Core residual info o(w), raw count info conditional variance scale Mp(1-p)[ln((1-p)/p)]²~2n ln d *a=2ln d w². Thus actual conditional grouped assigned information (I-lnq)/w⇒N(z,2ln d) in gate probability. No per-history trace mass concentration or pair collision upper needed for this lower.

## 4. Bound multi raw type multiplicity without weight floor

Let B_multi number raw faults in multi-count (>=2) complete blocks, under ACTUAL branch distribution after rotations. Annealed count law exactly raw Bernoulli from Section1, count sectors preserved, so
   E_actual B_multi= sum_blocks E[K_j 1_(K_j>=2)] <=N_blocks (mp)^2=O(mu mp)=o(w).
Choose deterministic b_multi→infty with E B_multi=o(b_multi), b_multi=o(w). Markov annealed and then conditional over gates imply actual conditional mass B_multi>b_multi=o_p(1). Unlike full upper crowd pattern conditioning, we DO NOT need b_multi ln n=o(w): no pattern surprise/encoding entropy paid, only type multiplicity constant^B, so b_multi=o(w) enough. This is why lower extends n²p=o(a^1.5), even slightly stronger than constant beta=2.

## 5. Actual heavy rank and arbitrary-comparator lower

Choose slack b_n→infty with b_n=o(w), b_n≫b_multi (times fixed ln type bound). Select ACTUAL branch groups with scalar assigned I<=lnq-b_n, B_multi<=b_multi, nonzero modes. Their conditional actual mass tends Phi(-z/sqrt(2ln d)) by Section3 and Section4. Since assigned GROUP weights sum1, number selected groups≤q exp(-b_n). For each such group, raw multi type outcomes count≤(d²−1)^B_multi (onefault modal group already one Kraus, noevent one), so actual Choi span rank ≤q exp[-b_n+b_multi ln(d²−1)] =q e^-margin, margin→∞, o(w). Actual Choi mass on span at least selected actual mass. This is physical exact Kraus rotation on actual spectral raw families; no scalar group weights as actual probabilities assumed. 

Final residual <L rows actual adjusted N(I close Id in diamond) differs from ideal by O(nL p)=O(mp)=o1, so ideal conjugation of heavy projector on output preserves rank, actual full Choi mass differs o1. Final carrier unitary harmless. Actual full output on tau trace-close tau by prior uniform HS twirl proof (local N(I)-I=O_d(p), averaged purity exp(C Mp²)=1+o). For arbitrary replacement sigma eigentrim Q of eigenvalues>exp(margin/2)/D, rank≤D e^-margin/2; actual output marginal mass≤e^-margin/2+||Phi(tau)-tau||1=o_p uniformly, gentle heavy projector compression retains mass-o. Comparator sigma⊗tau compressed cap exp(margin/2)/q times heavy rank≤q e^-margin gives o1. Thus half diamond to ANY replacement ≥Gaussian tail-o_p uniformly, restart and tau included. Matching upper only prior regimes (n²p→0 and candidate small constant); this note claims LOWER for wider n²p=o(a^1.5).

This is a distinct exact quenched count mechanism and lower proof independent of sparse n-scale pair clusters. No arbitrary beta<2 fixed claim; at such p, onefault-only Gram rotation misses multi-count entropy at order exceeding w. Rotating full count sectors might change correction and needs new analysis. No historical priority.
