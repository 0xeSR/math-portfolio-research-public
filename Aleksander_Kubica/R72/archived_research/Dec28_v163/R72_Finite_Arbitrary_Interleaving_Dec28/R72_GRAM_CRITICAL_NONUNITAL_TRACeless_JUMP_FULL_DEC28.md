# Full nonunital traceless-jump Gram critical profile at beta >= 5/2

Candidate substantial extension of R72_GRAM_CRITICAL_NONUNITARY_BISTOCHASTIC_CROWDED_DEC28.md. Noise N_p=(1-p)Id+p E, fixed TP CPTP E (NOT necessarily unital), whose normalized Choi support orthogonal to identity, canonical traceless normalized-HS Kraus modes B_b with weights r_b. Any fixed d>=2, stationary independent period-two exact2design 1D periodic full brickwork. p=n^-beta, fixed beta>=5/2. Weighted Gram correction kappa_r defined in prior notes (unchanged). At tuning M[h(p)+pH(r)-p kappa_r]=ln q+z w+o(w), all optimal/restart/tau half diamond distances converge in circuit probability to Phi(-z/sqrt(2ln d)). This is genuinely nonunital: e.g. d=3 TP channel with Kraus |2><1|, |1><2|, |1><3|, sums input effects I, output diag(2,1,0), all traceless; N_p nonunital for p>0. No arbitrary near-identity CPTP noise (scalar noevent required), beta<5/2 or historical claim. Candidate pending independent audit.

Proof uses crowded location conditioning, new NONUNITAL passive covariance transfer and averaged endpoint renewal bound. Unlike bistochastic case, conditional Choi mixing error need not be uniformly small for every P; weighted scalar P expectation suffices. Detailed below.

## 1. Prior parts preserved with exact modifications

All weighted Gram existence, correction positivity, local overlap second moments, temporal/spatial rates use only normalized traceless HS modes and independent exact2design gates, not unitality. E TP gives sum r_b B_b†B_b=I, while PSD output E(I) has normalized trace1 and operator norm<=d, so sum r_b B_b B_b†<=d I. Rotated normalized onefault mode ensemble pi_i=gamma_i/m thus
  sum pi_i A_i†A_i=I, sum pi_i A_i A_i†<=d I
gate-by-gate, because original onefault output effects at each slot conjugates of local E(I) tensor I. Orthogonality, tracelessness and polynomial cap unchanged.

Exact raw count law under actual histories (E TP), scalar assigned count law and annealed loggamma correction factorization need only TP. Thus Gaussian actual assigned info lower from R72_GRAM_CRITICAL_NONUNITARY_BISTOCHASTIC_JUMP_DEC28.md remains at beta>2, except arbitrary comparator trim uses approximate tau output marginal proved Section6. Local Choi supplied entropy exactly h(p)+pH(r) by E orthogonal identity.

Upper uses same n-scale cores L~Cn, crowded P recording RAW FAULT LOCATIONS only, pattern surprise r_n=o(w), b_bad endpoint beta=5/2 exact, free hard-core conditional law and joint occupancy <=z0^k with z0=mp/(1-p), m=nL. All conditional P channels TP (not unital), keep full E at marked faults, rotate isolated onefault sectors. Scalar global assigned info binary raw count minus isolated loggamma, conditional surprise shift, weighted light scalar mass s_g correct Gaussian tail as previous. Tiny/count exclusions uniform. Restrict retained patterns to B(P)<=b_bad=o(w/ln n)=o(n), as prior. Reserve actual independent noisy input prefix with o(w) entropy cost. Residual final incomplete block handled Section6.

## 2. Nonunital common covariance segment and passive transfer

For two free histories under same P, sum independently over all marked E Kraus types. Common marked channel segment E_seg (composition of specified local E and ideal unitary/identity maps) yields relative covariance CP map M on HS-vector covariance H (dimension q=D²), with Kraus left-right multipliers X↦A_i X B_j† where A_i,B_j independent two copies of actual segment Kraus. M is TP because E_seg TP (each input effect I), but generally not unital. If Y=E_seg(I), then exact
  M(I_H)=L_Y R_Y,
by summing independent output effects. If segment has B marked local faults, 0<=Y<=d^B I because each local E(I)<=d I, ideal conjugations preserve cap; tr Y=1 by TP. Thus
  e=Tr_H[P_s M(I_H)]=tr(Y²) in [1,d^B],
where P_s=|I)(I| normalized scalar rank-one projector; first equality since L_Y R_Y(I)=Y². Covariance superoperator HS norm of such common segments <=exp(C B) (each local marked Kraus family finite B_b op cap sqrt d gives fixed constant operator norm; ideal unitary conjugations norm1). Total B over pattern<=b_bad=o(n); hence amplification exp(o(n)). No arbitrary conditional segment unitality claim.

As prior bistochastic crowded note, free occupied blocks distance>2 from marked P, so between two active free clusters with any P marked segment there are distinct clean empty entire cores at both ends; if no P one clean empty core suffices. Initial/terminal marked segments have one clean neighboring free endpoint mixer, if free clusters exist. Condition all gates except selected clean mixer cores; occupied free weights/light tests fixed, selected gates independent. Replace fresh global second moments by Haar H with exp(-10n ln d) absolute error uniformly retained pair: core length Cn, free active polynomial cap product exp(O(n)), common marked norm exp(o n), number polynomial. No free clusters case exact TP covariance M on starting P_s, no approximation needed.

Haar invariant covariance basis P_s,Q=(I_H-P_s)/(q-1). Passive transfer H M H has
  s' = c s + (e-c) r/(q-1),
  r' = (1-c) s + (q-1-e+c) r/(q-1),
  c=Tr(P_s M(P_s)) in [0,1].
Proof: M(P_s) trace1 PSD by TP, scalar c. M(Q)=(M(I)-M(P_s))/(q-1) PSD trace1 with scalar (e-c)/(q-1). Exact formula by H projection. Initial marked segment only needs H on output because starts P_s; terminal only H on input because final scalar functional H-invariant. No-free entire common map can be represented as single passive transfer on P_s. All passive steps have r_a=1,r_b=e in generic earlier transfer notation, and traceless dcoeff<=1 since e>=1>=c. Entry scalar-to-traceless coefficient exactly 1-c, exit coefficient (e-c)/(q-1)=(1-c+e-1)/(q-1). Free active cluster transfer unchanged with c in [0,1], one-sided c=0,r_a=r_b=1, two-sided R_i=max(1,r_a,r_b) polynomial and dcoeff<=q/(q-1). Number all steps polynomial.

Zero-roundtrip scalar path is product all c<=product free c, paid by same conditional weighted Gram affinity monomer/dimer bound and surprise slack: averaged residual <=e^-lnq-b_n+r_n(1+o). Multiple (>=2) roundtrip paths total exp-small/q uniformly retained P: each trip contributes denominator q-1, endpoints now max exp(C b_bad) or polynomial R, number polynomial, so geometric bound [poly*exp(O(b_bad))/(q-1)]^ell for ell>=2, with b_bad=o(n). Middle d products<=1+exp-small. This pays nonunital large passive endpoint coefficients on higher trips.

## 3. One-roundtrip endpoint deterministic bounds

For exactly one trip i<j use coefficients
  alpha_i=(r_a,i-c_i) prod_(l<i)c_l,
  beta_j=(r_b,j-c_j) prod_(l>j)c_l
with common /(q-1) and d product<=1+exp-small. Passive entry and free one-sided entry have r_a=1, so sum their (1-c_i) preceding survival <=1 by telescoping over all steps. Passive exit separates normal (1-c_j) suffix survival (sums<=1 together with free one-sided normal) and extra (e_j-1) suffix survival. Free two-sided endpoint coefficient <=R_i.

If at least one free one-sided cluster, any nonzero roundtrip entry at/before first such, exit at/after last. Let S_pre and S_post sum two-sided free R strictly before first/after last free one-sided. Let B_suffix be number raw P marked faults in temporal segments AFTER last free one-sided cluster. Extra passive exit sum <=sum_(segments after) (e_j-1)<=d^B_suffix-1 (product dominates sum of increments of numbers>=1). Write T_suffix=d^B_suffix-1. Therefore total one-trip coefficient before denominator <=(1+exp-small)(1+S_pre)(1+S_post+T_suffix). This uses no unitality of marked segments; their count near END is the only new cost. Only-one-sided case possible i=j overcount harmless.

If no free one-sided, all free clusters paired (or none). Normal entry/exit sums <=1 as above; mixed normal/free-two-sided ≤2S, both distinct free two-sided ≤sum_(i<j)R_i R_j (no same-index endpoints). Extra passive exit sum<=T_all=d^B_total-1. Its product with entries ≤(1+S)T_all. Thus total one-trip coefficient <=(1+exp-small)[1+2S+sum_distinct R_iR_j+(1+S)T_all]. These bounds retain exact baseline 1 multiplying scalar selected pair probability, not total1 after restriction.

## 4. Scalar averaging: free paired windows plus exponential crowded renewal

Fix all gates for scalar estimates. Conditional on P, H,F independent scalar free hard-core histories. Condition on H's occupation/marks. Its free occupied indices distance>2, hence candidate F matching windows ±1 pairwise disjoint. Any specified k windows matched costs <=(3z0)^k by hard-core joint bound. Conditional on occupancy F modes independent and average R for each pair <=d+2 given fixed H mark: r_a average=1 by F input ensemble I, r_b average<=d by F output effect<=d I and H normalized HS, hence max(1,r_a,r_b)<=1+r_a+r_b. Distinct endpoint products average <=(d+2)^2. Cutoff dropping only enlarges positive sum.

All PRIOR free endpoint penalties average O(z0) uniformly P,g: S_pre/post sum geometric matched prefix/suffix windows, cross pre/post distinct cost O(z0²), all-paired case E S<=C k(3z0)^k=O(z0), distinct <=C k²(3z0)^k=O(z0²) for k=#H free marks. Need now average T_suffix and T_all terms over P with weights w_P. This is exact actual scalar averaging: draw P according to original raw Bernoulli probability, then H conditional free occupancy. The resulting raw location COUNT pattern (marked counts plus free occupied singleton counts) has EXACT original independent Bin(m,p) block counts. H modal marks don't affect occupancy. Retained P restriction can be dropped for positive upper penalty (only used in uniform moment op bound; raw scalar count averaging over all patterns valid). Gate laws independent all raw counts.

### Renewal domination lemma

Let raw block counts K_i iid Bin(m,p), N complete blocks, z=mp->0, occupied probability r=Pr(K>=1)=z+O(z²). Scan occupied blocks from RIGHT end, group successive occupied indices with gap<=2 into raw clusters. This matches marked P definition: cluster is free exactly when size one and its count K=1; every other cluster's occupied blocks all crowded, its marked raw count B=sum K in it. Conditional on rightmost occupied index (if none, trivial), its positive count has law K|K>=1, blocks to left independent untouched; extend indefinitely to left with same iid counts. Gaps between occupied blocks iid geometric(r), counts iid K|>=1 independent gaps. Thus infinite cluster size J geometric with success theta=(1-r)^2=1-O(z) (probability next occupied distance>2) and clusters iid, their counts independent J. The finite sequence consists of full infinite clusters until last possibly truncated at left boundary. Truncating can only reduce marked count and can turn a crowded singleton into a free one, never turn a full free into crowded or increase crowded count. Hence prefix-from-right marked counts before any fixed number of free clusters are dominated by infinite counterpart (if finite exhausts, extend further).

For fixed t0=d (or any fixed >1),
  E[t0^K | K>=1] = t0+O(z),  E[t0^K 1_(K>=2)|K>=1]=O(z).
Direct binomial moment: (1-p+p t0)^m=1+t0 z+O(z²), (1-p)^m=1-z+O(z²), Pr K=1=z+O(z²), numerator excluding 0/1 O(z²), divide r~z. Therefore infinite raw cluster weighted crowded moment
  A=E[t0^B 1_crowded]=O(z):
J=1 multi-count term O(z); J>=2 sum theta(1-theta)^(j-1)(t0+O(z))^j=O(z). Free probability f=1-O(z). Let B^(k) finite number marked raw events from right BEFORE (k+1)st free H singleton cluster, or all marked if fewer free. Infinite renewal consists of k+1 independent cycles of zero or more crowded then one free. Its tilted count moment per cycle f/(1-A)<=1+C z. Consequently uniformly finite N and conditional rightmost occupied,
  E[t0^B^(k)-1] <=(1+C z)^(k+1)-1.
No need bound number clusters N; finite dominated as above. Empty H case B^(k)=0.

### Suffix case at least one free one-sided

Let k be number H free marks in paired clusters strictly AFTER last free one-sided. Then all last k H free marks have F match in their ±1 windows; any P marked counts after last one-sided <=B^(k): if last one-sided belongs H, it is next (k+1)st free H mark; if belongs F, it lies after that next H mark or H exhausted, so subset. Thus T_suffix<=t0^B^(k)-1. Conditional raw H,P,g event this suffix count k costs at most (3z0)^k, ignoring all other restrictions. Weighted P,H expectation
  E[1_one-sided T_suffix] <= sum_(k>=0)(3z0)^k [(1+C z)^(k+1)-1]=O(z).
(The summand difference <=C'z(k+1)(1+Cz)^(k+1); geometric sum.) For extra product S_pre T_suffix, write prefix R sum by i-th paired H mark from start, i>=1. On one-sided case these prefix windows disjoint from last k suffix windows (otherwise impossible). Conditional probability <=(3z0)^(i+k), average R_i<=C_d over F marks. Integrate raw H renewal bound:
  E[1_one-sided S_pre T_suffix] <=C sum_(i>=1,k>=0)(3z0)^(i+k)[(1+Cz)^(k+1)-1]=O(z²).
This handles last one-sided F-only, H empty or all H paired with F unmatched: prefix/post sets still disjoint on event, H windows conditions remain necessary.

### All-paired case

If no free one-sided, all k H free marks have F matches, conditional probability <=(3z0)^k; S average with event <=C k(3z0)^k. Thus
  E[1_allpaired (1+S) T_all] <= C E_raw[(1+k)(3z0)^k (t0^B_total-1)].
Bound using infinite raw cluster extension. If finite cluster count ell=0 expression0. Otherwise finite clusters match first ell infinite clusters except last truncation; assign infinite cluster weight W=3z0 if free, t0^B if crowded. E W=3z0 f+A=O(z). The finite product (3z0)^k t0^B_total <= product first ell infinite W: if last changes free→crowded on extension, replacement 3z0≤1 by t0^B>=1 increases, if remains crowded counts only increase. Also k<=ell. Drop event actual cluster count ell and sum:
  E_raw[(1+k)(3z0)^k (t0^B_total-1)] <= sum_(ell>=1)(1+ell)(E W)^ell=O(z).
Independent infinite clusters justify product expectation, anchor conditioning uniform. This includes k=0 crowded-only patterns; their exponential cost is small in raw marginal even if individual P worst-case.

Combining free endpoint and passive renewal bounds, positive one-trip baseline penalty averaged over original P weights and scalar H,F, gates, is O(z0)=n^-Omega(1). Restricting light/patterns only reduces this positive penalty. Baseline 1 still weighted selected conditional pair mass s_(g,P)^2. No uniform conditional P mixing claim: we need weighted expectation only.

## 5. Actual light trace concentration and averaged Choi mixing

For fixed retained P and free h, marked E maps TP (not unital) preserve trace of positive evolution Y, all ideals unitary. If first free mark preceded no marked E, Y=I before it. If preceded marked segment, allowed distance>2 guarantees clean entire core before first free mark; every later free mark also has such clean core by same-history spacing. Condition all gates except these independent clean mixers, including occupied free marks (weights fixed). At each free mode A after fresh mixer, previous PSD Y trace m, expected new normalized trace m exactly by first design. Haar variance <=R D m²/(q-1), moment gap error <=exp(-cL) R D m², exactly prior bistochastic note; PSD bound tr Y²<=D m² and tr A†A=1, no common unitality needed. Thus E new trace²≤(1+exp-small)m²; propagate at most Cmu free marks (marked TP maps preserve trace), starting m=1. E m_h=1 and E(m_h-1)²<=exp-small conditional occupied gates, uniformly P. No raw type branch identification. Empty free h all common TP, trace1.

Weighted Cauchy over free histories yields E|Tr J_L,P-s_(g,P)|²<=exp-small uniformly P. Pairwise purity transfer Sections2–4 gives WEIGHTED estimate summed over retained P:
  sum_P w_P q E Tr J_L,P² <= sum_P w_P E s_(g,P)^2 + n^-c.
Zero-trip residual uniformly superpoly, higher trips/moment errors uniform exp, one-trip positive penalty averaged O(z0). From trace discrepancy, subtract centers:
  sum_P w_P q E||J_L,P-s_(g,P) I/q||₂² <=n^-c.
Weighted Cauchy/Jensen gives sum w_P E||J_L,P-s_(g,P)I/q||1<=n^-c/2 (weights sum<=1). Aggregate actual CP light Lambda_L=sum retained P w_P Lambda_L,P <=_CP actual core channel, s_g=sum w_P s_(g,P), so trace-norm expectation polynomial small by triangle. This is sufficient even though individual common nonunital patterns can have highly biased outputs.

## 6. Residual, reference-complete upper, and nonunital comparator lower

Final incomplete block residual <L rows has actual local mixture noise. Its channel differs in diamond from same ideal circuit by <=2 n L p=O(n² p)=n^-Omega(1) via telescoping per local N_p−Id, regardless nonunital. Compose actual residual after aggregated light CP (effect<=I); Choi light error to s_g I/q gains at most polynomial-small (ideal preserves uniform comparator, CP light trace<=1), so same polynomial trace bound. No unital contraction assumption on residual. Actual full suffix includes residual. Actual noisy prefix resolver and CP clipping/effect smoothing apply unchanged for arbitrary CPTP local N_p Choi impurity p; light complete norm to s_g replacer, true remainder CP effect 1-s_g+o, full half diamond upper 1-s_g+o. Scalar light mass gives Gaussian upper to tau.

For lower and restart, actual total output on tau converges in trace to tau, with short self-contained proof. Let tr normalized, X=D rho so tr X=1. Local N_p TP gives tr N_p(I)=1 and ||N_p(I)||₂,tr²=1+O(p²), since N_p(I)=I+p(E(I)-I), traceless perturbation bounded fixed d. For a pair full gate, exact2design conjugation averages any input operator coefficient covariance on identity/traceless split; local pair noise map T=N_p⊗N_p has identity norm²=1+O(p²), average squared traceless gain
  [||T||_{HSsuper}²-||T(I)||₂,tr²]/(d^4-1) <=1,
because ||T||_{HSsuper}²=d^4 Tr J_T²<=d^4 for any TP CP (normalized Choi trace1), and ||T(I)||²>=1. Tensor disjoint pair gates implies expected global output HS squared <=(1+C p²)^n times input HS squared (decompose tensor identity/traceless coefficient sectors; each averaged pair quadratic form scalar on sectors). Iterate independent rows starting X=I: E||D Phi(tau)||₂²<=exp(C M p²)=1+o(1), since M p²=mu p->0. Hence E||Phi(tau)-tau||1<=sqrt(exp(C M p²)-1)=o(1) by normalized HS/Cauchy. This applies total actual circuit including prefix/residual. 

Actual Gaussian heavy-rank lower beta>2 from prior nonunitary jump proof requires only TP for exact actual count law and annealed Z correction, as Section1. For arbitrary replacement sigma high-eigenvalue projector Q_out above e^(b/2)/D (b=o(w), b->infty), rank≤D e^-b/2, actual Choi marginal mass on Q_out <=e^-b/2+||Phi(tau)-tau||1=o_p(1) uniformly sigma. Gentle compression onto complement loses o_p(1) Choi heavy mass; comparator compressed cap e^(b/2)/q times heavy rank≤q e^-b gives o1. Thus all arbitrary-comparator half diamond distances lower Gaussian, uniform even gate-dependent sigma. Restart differs from tau replacement by half trace output difference=o_p. Match upper and lower for beta>=5/2.

No extension to E with nontraceless local identity component or general nonunitary noevent carrier: scalar noevent and orthogonal local Choi split critical to this proof. No beta<5/2 or historical claim.

