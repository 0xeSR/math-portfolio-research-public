# General weak CPTP noise: canonical Gram-corrected Gaussian converse at beta >= 5/2

Candidate one-sided theorem, pending independent audit. Covers NONSCALAR noevent Kraus (e.g. amplitude damping), unlike exact full traceless-jump mixture theorem. Fixed local d, stationary period-two exact2design independent pair gates on periodic 1D full brickwork. Local homogeneous CPTP N_n has normalized Choi eigenvalues 1-p,p r_b (positive r_b sum1, fixed finite support size ≤d²−1, r_min≥r*>0 uniformly), p=n^-beta, fixed beta>=5/2. Eigenoperators A0,A_b normalized orthonormal HS. Local noise may vary n, no assumed convergence. Define deterministic ideal Gram correction kappa_n from projected traceless modes and polar-adjusted gate distribution below. At depth tuning
  M[H(J_N)-p kappa_n] = ln q+z w+o(w),
M=nt,mu=Mp,a=ln1/p,w=sqrt(n a),q=d^(2n), H(J_N)=h(p)+pH(r), all optimal/restart/tau half diamond distances have liminf in probability >=Phi(-z/sqrt(2ln d)). If projected modes and gate laws fixed, kappa_n is the corresponding constant; in general n-dependent correction included in tuning. No matching upper or arbitrary beta<5/2 claim. No historical priority.

## 1. Polar carrier and ideal traceless Gram

TP gives (1-p) A0† A0+p F=I, F=sum_b r_b A_b†A_b, 0<=F<=dI. Hence A0 invertible for small p, polar A0=V P with unitary V and positive P=I+O(p) in op norm. Factor output carrier V from all Kraus operators: replace normalized A0 by P, jumps B_b=V†A_b, still orthonormal normalized HS. Absorb V^(tensor n) into following ideal row as deterministic right multiplication of each full pair gate, preserving exact2design and independence. Final V output unitary leaves tau invariant and rotates arbitrary comparator equivalently; first ideal row exceptional law irrelevant to Gram (it factors common right unitary). Adjusted bulk gate laws stationary period-two for each n.

Orthogonality tr(P B_b)=0 in normalized HS sense implies tr B_b=O(p), since P-I=O(p), norm B_b=1. Project each B_b onto traceless subspace and orthonormalize finite family via Gram polar: projected Gram differs identity by O(p²), so obtain traceless orthonormal normalized HS modes Bhat_b with ||Bhat_b-B_b||∞=O(p) uniformly fixed d. All op norms ≤C_d. Define IDEAL weighted singlefault Gram Ghat_(N,L) for N-site periodic ring and L ideal rows using these Bhat_b inserted at one site/time, weighted columns sqrt(r_b). For each physical n noise parameters/gate laws fixed, take auxiliary N→infinity and L_even→infinity as previous notes:
  kappa_n = H(r)+lim_L lim_N E Tr Ghat lnGhat/(N L).
All prior Gram existence, positivity, timing/spatial rates apply to these normalized traceless orthonormal (not necessarily unitary) modes; constants uniform fixed d because weights ≤1, exact2design overlap second moment, finite type count. In particular kappa_n finite bounded above and below by positive d-dependent constants, and for actual ring n and L even dyadic multiple of L0~sqrt n with L~C n,
  (nL)^-1 ETr Ghat_(n,L) ln Ghat_(n,L)
     = kappa_n-H(r)+O(ln n/sqrt n),
  ETr Ghat²=O(nL).
Use prior spatial finite-size bound at L0 and uniform finite-n time doubling via cross-Gram fidelity O(n) (exponential local overlap tail plus negligible polynomial/sqrt q term). This avoids assuming spatial lightcone smaller than n at L itself. All correction constants refer to adjusted local gate laws and orthogonalized Bhat, not actual block Choi eigenvalues; discrepancy controlled below.

## 2. Actual block Kraus norms and Gram entropy perturbation

Partition physical adjusted circuit into equal complete even L~Cn blocks and residual <L rows. Let m=nL, mp=Theta(n^(2-beta))=o1. Raw physical Kraus history within block: k jump slots with types b and m-k dominant noevent P factors, ideal gates between. Write actual Kraus product sqrt(q_h) K_h, scalar raw factor q_h=p^k(1-p)^(m-k) product r_b, K_h product normalized P/B and ideal unitaries. Let x_h=tr(K_h†K_h), tr global normalized. Uniform
  x_h<=exp(C mp) d^k
because ||P||∞<=1+Cp and normalized B_b op<=sqrt d. For onefault at slot s,type b, replace all P factors by I and B_b by Bhat_b: operator telescope with m small perturbations and one bounded B gives ||K_(s,b)-Khat_(s,b)||∞<=C mp. Hence x_(s,b)=1+O(mp) uniformly.

Rotate ACTUAL onefault Kraus sector (noevents P retained inside its normalized vectors) by its weighted Gram G with columns sqrt(r_b)K_(s,b) in normalized HS. Eigenvalues gamma_i>=0 yield actual scalar normalized-HS Kraus weights lambda_i=w1 gamma_i, w1=p(1-p)^(m-1); orthogonal eigenoperators normalized if gamma>0, zero operators omit. All other raw histories unchanged. Assign their scalar weights by ACTUAL normalized HS masses lambda_h=q_h x_h (not raw probabilities). These weights sum1 for every block/gate draw by exact TP and unitary Kraus mixing. Every normalized product has common first ideal row as right factor, so Gram, all lambda, and measurable Gram diagonalizing rotation can be chosen independent of first ideal row gates.

Perturbation: let V_actual,V_ideal be column matrices weighted as above. Their HS/Frobenius norms O(sqrt m), difference <=C sqrt m mp. Thus ||G-Ghat||1<= (||V||F+||Vhat||F)||V-Vhat||F<=C m mp. Both spectra in [0,Cm], number eigenvalues O_d(m). Sorted eigenvalues alpha_i,beta_i satisfy sum|alpha-beta|≤this trace norm (Hermitian eigenvalue L1 perturbation). It follows
  |Tr G lnG-Tr Ghat lnGhat| <=C m mp ln n,
  |Tr G (lnG)^2-Tr Ghat (lnGhat)^2| <=C m mp (ln n)^2.
Here 0 ln^k0=0. Direct justification avoiding hidden entropy normalization: for f_k(x)=x ln^k x, k=1,2, derivative absolute on [0,Cm] ≤C(1+|ln x|^k); for interval length delta, integrate, using decreasing |ln x|^k on (0,1) to upper by integral from0 to min(delta,1), giving
  |f_k(x)-f_k(y)|<=C delta[(ln(Cm+e))^k+1+1_(delta<1)ln^k(1/delta)].
Sum delta<=C m mp, number O(m). For small delta≤e^-1 (or smaller fixed), delta ln^k(1/delta) concave (k=1 immediate, k=2 second derivative 2(ln delta+1)/delta≤0), Jensen with zeros yields O(m mp ln^k(1/mp)); larger deltas term O(delta). Since mp polynomial small, log factors O(ln n). This proves claims. For ideal Gram, Tr Ghat ln²Ghat≤C[#eigenvals+Tr Ghat²], scalar x ln²x≤C(1+x²); expectation O(m). Actual difference o(m) since mp ln²n→0. Thus ETr G ln²G=O(m).

Noevent scalar x0 is actually 1+O((mp)^2), deterministically. Sum onefault assigned weights =w1 sum_(s,b)r_b x_s=P1[1+O(mp)], P1=m w1. Sum multi assigned weights ≤exp(Cmp) ∑_(k>=2) BinProb(m,p,k)d^k=O((mp)^2); original scalar multi same order. Exact block TP trace sum1 implies |lambda0-(1-p)^m|=O((mp)^2). Divide lambda0 raw factor near1. Thus |ln x0|≤C(mp)^2. No assumption uniform normalized noevent operator near identity beyond deterministic O(mp) used only in onefault perturbation.

## 3. Actual count law approximately binomial on fluctuation scale (uniform in input)

Let F_B=sum r_b B_b†B_b, tr_local F_B=1, cap≤d. For each block, ideal onefault aggregate effect normalized by m is
  F_avg=(1/m) sum_(row j,site i) U_prefix(j)† (F_B)_i U_prefix(j)
using actual normalized B (noevents replaced by I); U_prefix through row j. It concentrates around I in global op norm with prob≥1-exp(-c n):
  ||F_avg-I||∞<=C/sqrt L.
Proof: write centered sum row by row. Given earlier prefix, fresh row consists disjoint independent pair gates. For each pair, contribution conjugating (F_B-I) on its two sites additive, conditional mean zero by exact1design pair twirl (traceless), norm≤C_d. Other disjoint pair gates commute with those local observables; reveal row pair gates individually, each contribution a bounded Hermitian matrix martingale difference in global earlier-prefix frame. At next row prefix known. Matrix Azuma over nL/2 differences bounds tail at t=C n sqrt L by 2D exp(-t²/(C' nL))=exp(-c n) choosing C large (D=d^n). Divide m. Union all polynomial blocks at critical t~n^beta/ln n, so all block gates good with probability1-o1. This is concentration of effect independent arbitrary probe, no condition on actual branch states.

Actual onefault count-group effect E1 (unchanged by Kraus rotation) differs w1 times ideal aggregate effect by op <=C m w1 mp using singlefault deterministic operator telescope from Section2 (can use B instead of Bhat). Thus on good circuit,
  ||E1-P1 I||∞<=C mp(1/sqrt L+mp).
For each k>=2 count group, positive effect cap ≤exp(C mp) d^k BinProb(m,p,k) I by normalized branch op bounds. Hence multi count-group total cap O((mp)^2) and sum weighted (k-1) of caps O((mp)^2). Noevent determined by TP. For ANY input state (including conditioned previous Kraus history and arbitrary reference), probability actual block count>=1 differs theta=1-(1-p)^m by <=epsilon=C(mp/sqrt L+(mp)^2); conditional expected extra count beyond first O((mp)^2).

Couple sequential actual count process, conditional on a fixed good circuit and maximally entangled actual input, with independent target counts K'_j~Bin(m,p). At each block use fresh uniform random variable to couple actual event flag probability (given prior actual history) with fixed theta target flag, mismatch <=epsilon; target flags iid because thresholds deterministic and uniforms fresh. Then sample actual branch/count conditional its flag per true instrument law and target count conditional target flag using independent binomial conditional probabilities (target counts iid, possible auxiliary randomness fresh). Pathwise |K_j-K'_j|≤flag mismatch+(K_j-flag_j)+(K'_j-flag'_j). Conditional expected each ≤C(mp/sqrt L+(mp)^2), uniformly prior states. Summing gives conditional E|K_total-K'_total|<=C(mu/sqrt L+mu mp). Residual <L rows expected actual count <=C mp uniformly previous state: each local normalized jump event effect ≤d p I, sum slots. Can append independent residual Bin counts to target, same small expected. Thus with total M slots, K'_total~Bin(M,p), and
  a E|K_total-K'_total|/w <= C a(mu/sqrt L+mu mp+mp)/w ->0
uniform good circuits: L~n, a mu/sqrt L=O(sqrt n), a mu mp=O(n^(3-beta))<=O(sqrt n) at beta>=5/2, w~sqrt(n ln n). This supplies conditional binomial CLT for ACTUAL count at information scale, not claiming exact binomial distribution or conditional independence.

## 4. Actual assigned self-information decomposition and concentration

For each complete block assign weights lambda from Section2 (actual normalized-HS masses), sum1. Rotate all onefault sectors exactly. For residual use original scalar raw weights q_h summing1, no rotations; actual branch probabilities can differ but info contribution small by count cap. Whole assigned history scalar weight is product of block/residual assigned weights, sums1 for every circuit. Actual Choi branch distribution is trace mass of exact product Kraus histories, not this scalar product law.

Let I=-ln assigned product weight under ACTUAL Choi history distribution. It decomposes
  I=I_raw(K_total)-Z+R_other,
  I_raw(k)=k a-(M-k)ln(1-p),
  Z=sum rotated onefault block outcomes ln gamma_i.
R_other contains -ln x0 on noevent blocks, raw type term sum -ln r_b and -ln x_h for each multi block, and raw type term residual. Noevent absolute total O(N_blocks(mp)^2)=O(mu mp) deterministic. Multi raw type terms expectation O(mu mp) because -ln r_b uniformly bounded, actual count extra cap Section3 (or annealed scalarization below); residual raw type O(mp).

For multi log x_h terms, annealed actual branch marginal of a given block equals its actual block HS mass lambda_h: condition prior actual state/history (independent current gate draws), average fresh first ideal full matching exact1design, common right factor of all block raw/rotated Kraus independent first; effect scalarizes to normalized trace lambda_h. Future outcomes summed TP don't affect this. Therefore annealed expectation sum multi |ln x_h| per block =E ∑ raw q_h x_h |ln x_h| on k>=2. For x_h<=1, x|ln x| bounded; for x>1 cap exp(Cmp)d^k yields x ln x≤C d^(2k) for k>=2 (d fixed). Scalar Bin sum bound O((mp)^2). Thus E|R_other|=O(mu mp+mp)=o(w). Conditional Markov over gates implies actual conditional probability |R_other|>eta w tends0 in gate probability.

Loggamma Z has exact ANNEALED independent-block law even actual branch probabilities state-dependent. For each block multiply onefault rotated Kraus branch by Fourier scalar gamma_i^(iu), other branches multiplier1. Its weighted effect before first ideal row is independent that row. Averaging fresh full matching exact1design gives scalar identity with coefficient ∑ onefault w1 gamma_i^(1+iu)+∑ other actual scalar lambda. Work backward through independent blocks (residual has multiplier1 TP) to factor characteristic function. Thus Z is independent scalar sum annealed. Its mean
  E Z =N_blocks w1 ETr G lnG =mu(kappa_n-H(r))+o(w),
because ideal correction uniform O(ln n/sqrt n), actual Gram perturbation O(mp ln n), w1/p=1+O(mp), residual count O(mp). Quantitative errors mu ln n/sqrt n=O(sqrt n), mu mp ln n=O(n^(3-beta))<=O(sqrt n), mu mp=o(w). Variance <=N_blocks w1 ETrG ln²G=O(mu) by Section2. Chebyshev joint and conditional Markov yield actual conditional Z centered at mu(kappa_n-H(r)) with o_p(w) deviations in gate probability.

Combine actual count coupling CLT Section3, R_other, Z conditional concentration. The supplied entropy H(J_N)=h(p)+pH(r), tuned mean M H−mu kappa_n= M h(p)-mu(kappa_n-H(r)) =lnq+z w+o(w). Therefore ACTUAL conditional assigned self-information:
  (I-ln q)/w ⇒ N(z,2ln d)
in probability over gates, pointwise CDF. This uses elementary conditional Slutsky sandwich, not annealed CLT alone.

## 5. Heavy rank and arbitrary-comparator lower

Choose deterministic slack b_n->infinity, b_n=o(w). For each actual circuit, assigned weights over all product Kraus histories sum1, hence at most q e^-b_n histories with I<=lnq-b_n. Actual Choi span of their vectorized products has rank at most this and actual mass >=actual conditional heavy probability, which tends Phi(-z/sqrt(2ln d)) by Section4. No arbitrary input/reference upper asserted.

Output on tau trace-close tau for total actual channel: as prior nonunital mixture note, local N TP and dominant polar P=I+O(p) plus jump norm cap imply N(I)-I=O(p) traceless, normalized HS norm²=1+O(p²). Pair exact2design averages HS squared gain of pair noise on identity sector ≤1+Cp², traceless average <=1 since HS superoperator Frobenius²=d^4 Tr J_pair²<=d^4. Tensor disjoint pair gates, iterate independent layers starting I, E||D Phi(tau)||₂²<=exp(C M p²)=1+o1; normalized HS Cauchy gives E||Phi(tau)-tau||1=o1. Final carrier unitary leaves tau and norm unchanged.

Any comparator sigma, possibly circuit-dependent, high eigenvalue subspace Q_out above exp(b_n/2)/D rank≤D e^-b_n/2. Actual output marginal mass <=e^-b_n/2+||Phi(tau)-tau||1=o_p(1) uniformly. Gentle projection of heavy Choi effect onto output complement loses o_p(1) mass; comparator sigma⊗tau compressed cap exp(b_n/2)/q gives expectation ≤exp(-b_n/2). Thus half diamond to any replacement at least Gaussian tail-o_p(1). Restart comparator included, and tau/restart differ by o_p(1) separately. This proves one-sided theorem.

No matching full critical upper for general nonunitary noevent P; fresh nofault gaps are nonunitary, and conditioned count-sector CP maps need not TP. Existing exact full traceless-jump mixture theorem is separate and does not solve this. No historical claim.

