# Sharp O(1/L) Gram entropy convergence and full critical profile for n²p ≤ c_* log(1/p)

Candidate extension of root-audited g=o(sqrt a) and pending/audited g=o(a) H/E refinement, same arbitrary homogeneous local CPTP N_n (fixed d, Choi impurity p, arbitrary relative eigenweights), stationary independent exact2design gates in periodic 1D full brickwork, canonical ideal Gram correction kappa_n. There exists sufficiently small positive constant c_*(d) (depends fixed moment-gap constants, no noise-specific relative weight floor) such that for
   g=n²p <= c_* a,   a=ln1/p=Theta(ln n),
full exact Gaussian critical theorem holds at M[H(J_N)-p kappa_n]=lnq+z w+o(w), all best/restart/tau complete half diamond distances ->Phi(-z/sqrt(2ln d)). In particular g~c log n small positive coefficient, beyond g=o(log n). Not arbitrary log coefficient or fixed beta<2. Pending independent audit. New exact Gram dephasing inequality removes log L loss, permitting smaller microblocks and pattern cost. Marked B cutoff uses bounded-dependence concentration rather than Markov to keep B/L small FIXED, sufficient for exp errors.

## 1. Exact binary dephasing entropy bound by cross-block trace norm

For any density matrix rho partitioned into two orthogonal coordinate blocks,
   rho=[[A,C],[C†,B]], Delta rho=diag(A,B).
Define unnormalized block-diag sigma=diag(A+|C†|, B+|C|). Then sigma>=rho: sigma−rho=[[|C†|,-C],[-C†,|C|]] PSD, because polar C=U|C| (partial isometry, |C†|=U|C|U†) gives block factor [U;-I]|C|[U†,-I]. Trace sigma=1+2||C||1. Put normalized sigmahat=sigma/Tr sigma, block diagonal.

Exact relative entropy Pythagorean identity
 D(rho||sigmahat)=D(rho||Delta rho)+D(Delta rho||sigmahat),
and D(rho||Delta rho)=S(Delta rho)−S(rho), by block-diagonal logs: Tr rho log any supported block-diag equals Tr Delta rho same. Support: PSD rho implies if x in ker A, rho annihilates (x,0) since its quadratic form zero for PSD, likewise ker B. Hence supp rho subset supp Delta rho. Also sigma>=rho ensures supp rho subset supp sigma; Delta rho<=sigma ensures its support included. Logs well-defined on relevant supports (zero-eigenvalue contributions convention). Pythagorean therefore exact; nonnegativity D(Delta||sigmahat).

Log monotonicity with singular support rigor: for epsilon>0, sigma+epsilon I>=rho+epsilon I>0, so log(sigma+eps I)>=log(rho+eps I) as operators. Multiply by rho trace, then eps→0; supp rho contained supp sigma, all limits finite (finite dimension, zero weights on kernel), yields Tr rho(log rho−log sigma)≤0. Thus
   S(Delta rho)−S(rho) <=D(rho||sigmahat)
     =Tr rho(log rho−log sigma)+ln Tr sigma
     <=ln(1+2||C||1)<=2||C||1.
No dimension/rank/log entropy continuity loss. This inequality is standard coherence-robustness style argument, no standalone novelty claim; its use improves canonical Gram rate. Weighted normalized Gram state PSD trace1 fits directly.

## 2. Uniform canonical Gram temporal AND spatial O(1/L), O(L/n) rates

Use weighted ideal singlefault Gram G_(n,L) from prior notes, trace m=nL, type-column weights sqrt r_b, finite type count<=d²−1, arbitrary normalized traceless orthonormal Bhat_b, fixed stationarity per n local data. Define normalized correction defect c_(n,L)=ETr G logG/m+H(r), spatial limit c_L (auxiliary infinite ring), kappa=lim_even L c_L=sup c_L via temporal superadditivity. Same no-floor uniform Gram existence positivity etc as prior. 

Temporal comparison between 2L-block and its two L-half principal blocks: normalized Gram rho=G_(n,2L)/(2nL), pinching to time halves. Defect difference exactly entropy increase S(Delta rho)−S(rho), because normalized trace fractions 1/2 and equal block laws, constant H(r) cancels. More explicitly at expectation c_(n,2L)−c_(n,L)=E[S(Delta rho)−S(rho)] since each principal normalized block has trace1 and same law (ideal common frame cancellations and even L). Cross offdiag C=G_AB/(2nL). Its trace norm ≤sum abs entries; for time separation g across boundary at most g row pairs, spatial candidate sites ≤n(2g+1) by finite-speed local support (any fixed typed traceless mode, raw overlap zero outside cone), type weight factor sum sqrt(r_b r_c)≤d²−1. Exact local second moment gap gives expected absolute raw overlap ≤C e^-cg+(q-1)^-1/2 (Cauchy squared entry gap). Sum across g≤2L:
   E||G_AB||1 ≤C_d n+O_d(n L³/sqrt q).
Hence §1
   0<= c_(n,2L)−c_(n,L) <=C_d/L+O_d(L²/sqrt q).
Send n→infty fixed L for c_2L−c_L≤C/L. Dyadic telescope plus temporal superadditivity (Fekete limit exists) gives
   0<=kappa−c_L<=C_d/L.
Uniform finite-n dyadic extension up to polynomial L also O(1/Lbase), exponential q remainder negligible. No log L.

Spatial finite-size at L=o(n): compare n ring to arbitrarily large multiple-N ring cut into contiguous n-site segments. Remove boundary strip width2L from each segment edge (and same ring seam in n), raw physical slot fraction b=O(L/n). Interior Gram entries jointly same law between n and each segment (causal dependency radius L, no seam), cross-interior different segments zero (spatial dist>4L>time gap). Full interior larger-ring Gram block diagonal over segments, same normalized expected entropy defect. Boundary normalized expected defect O_d(1) uniform via squared-overlap sum per anchor, trace convexity and H(r) bounded. Now use §1 to bound binary interior/boundary pinching discrepancy by cross norm O(b), not h(b): each boundary typed anchor has expected abs raw overlap sum over all other slots ≤C_d+O_d(L²/sqrt q) (sum g geometric times O(g) candidate sites/types, weighted sqrt r factors bounded finite d; equal row other labels orthogonal). Sum over boundary slots O(b nL), normalized cross trace norm ≤C b (and negligible remainder). Same larger ring. Thus total normalized defect = (1-b) interior defect+b boundary defect+pinching loss in [0,O(b)] in expectation. Compare rings, interior same, bound |c_(n,L)−c_(N,L)|≤C b. Send N→infinity fixed n,L, obtain
   |c_(n,L)−c_L|≤C_d L/n.
Therefore uniform for local data no eigenweight lower bound,
   m^-1 ETr G_(n,L) logG_(n,L)=kappa_n−H(r)+O_d(1/L+L/n).
Gram log² moments ETrG ln²G=O(m) unchanged by squared-overlap inequality x ln²x≤C(1+x²). Positivity uniform lower1/[4(d^4−1)] via same-mark weighted adjacent 2x2 pinch, upper uniform O(1). All exact partial trace and normalized type weights as previous. This sharpened convergence is the needed critical entropy rate.

## 3. Microblock L=√n/a, crowded cap concentration and scalar information

Let p=g/n², g<=c_* a, a Theta ln n, gbar=max(1,g). Choose L even nearest sqrt n/a (not sqrt(n/g)); L→∞, o(n), m=nL. Then zeta=mp=gL/n≤c_* /sqrt n up to constants, z0=mp/(1-p)~zeta. μ~2ln d n/a, w=sqrt(n a). Using §2 Gram mean error
   μ(1/L+L/n)=O(sqrt n)+O(L/a)=o(w).
Omitted crowded loggamma expectation O(μmp)=O(c_* sqrt n/a)=O(c_* L)=o(w), same scalar corrected CLT.

Expected marked crowded raw count B: B_i=K_i 1_i crowded, raw counts iid Bin(m,p), crowded if K_i>=2 or occupied neighbor at index distance<=2; E B_i=O(zeta²). Also E B_i²=O(zeta²):
- multi term E[K_i² 1_(K_i>=2)]≤C E[K_i(K_i−1)]≤C zeta² because for k>=2 k²≤2k(k−1);
- neighbor term E K_i² times P(other occupied within2) ≤(zeta+zeta²)*C zeta=O(zeta²) by independence.
B_i depends count indices i±2, so Cov(B_i,B_j)=0 if |i−j|>4, otherwise absolute ≤sqrt(E B_i² E B_j²)≤C zeta². Thus Var B≤C N zeta²=O(μ mp)=O(c_* L), expectation≤C_1 c_* L (constants fixed d,a Θ, t critical). This bounded-dependence concentration replaces Markov with diverging cap factor.

Choose small fixed delta_b>0 (chosen below to pay microgap exponent), set b_bad=ceil(delta_b L). Choose c_* sufficiently small C_1 c_*<delta_b/2. Then Chebyshev
  P[B>b_bad]≤C c_* L/(delta_b L/2)^2=O(1/L)→0.
No need b_bad/o(L), ratio fixed delta_b. Pattern log count O(b_bad ln M)=O(delta_b sqrt n)=o(w), surprise r_n=o(w) larger, light slack b_n=o(w)≫r_n+b_bad+mu/L+ln n. Here mu/L≈sqrt n=o(w). Raw P spacetime isolation at R=L: triple expected O(μ(npL)^2)=O(c_*²/a)→0, near spatial pair O(μ p L²)=O(c_*/a²)→0. Marked temporal clusters ≤2 with disjoint causal supports. Same controlled scalar P patterns and free isolated modal weights; raw types physically retained, no entropy probability claim.

Exact full raw matched actual/synthetic comparison O(Mp²)=O(g/(n a))=O(1/n), residual actual map near ideal O(nLp)=O(c_*/sqrt n), output tau close. Prefix entropy reserved o(w). Global scalar assigned I_global binary count−isolated ideal loggamma CLT as prior, weighted P surprise o(w), all excluded mass o1. Tiny gamma cutoff and free count same. For arbitrary small p e.g. g→0, all these conditions stronger/slacker, c_* chosen uniform.

## 4. H/E path and endpoint constants with g<=c_* a

Small outer gap threshold G_blocks=ceil(delta n/(gbar L))+2, physical clean gap ≳delta n/gbar≫L. Scalar deterministic density K=C_K ln n via unordered K anchor bound μ[C' delta(g/gbar)+O(nLp)]^K=o1 choose delta small; pair union outer cap2K. Dominated iid cluster continuation O(zeta G_blocks)=O(delta+zeta), choose delta after fixed per-event t to ensure t^32 moments uniform. Outer allocated boundary firstdesign rows as prior, NORMAL averaged covariance bistochastic exact.

Inner microgap mass/overlap errors epsilon_micro≤exp(-c_m L) for fixed c_m>0 depending local moment gap and polynomial op caps: K=Oln n, log amplification O(K ln n)=Oln²n=o(L). Marked raw temporal clusters disjoint, same conditional Lemma A/B. Overall scalar c outside factor exp(C_B Btotal) from passive marked counts, with C_B fixed depending d (each raw marked synthetic CP effect cap fixed, etc). Choose delta_b small at this stage so C_B delta_b < c_m/4 (if other marked factors constant multiples, choose using maximum constant). Then epsilon_micro exp(C_B b_bad)≤exp(-3 c_m L/4+O(1)), still superpoly. This is only place previous o(Bcap/L) replaced by small fixed ratio; all other Bcap factor paid by entropy slack or q exponent. 

Outer signed H/E remaining gap eps=e^-c n/gbar, averaged small cluster norm B_n=exp(O(ln²n)), long mixed-run threshold R0=ceil(C_R gbar) chosen from sqrt q eps^l suppression, short mixed cap B_*=exp(O(gbar ln²n))=exp(o(L)) because gbar<=c_* a=Oln n, L≈sqrt n/a. Diagonal E-runs δ_gap^l with δ_gap=e^-c' n/gbar, long/all-normal mixed suppression exact uniform/trace annihilation. Higher paths q^-2 times exp(o n) (Bcap=O(L)), diagonal E-run errors exp(-c n/gbar) times B_* and marked factor still tiny. Outside BAD singleton epsilon_micro pays exp(C_B b_bad) and exp(o L) endpoint poly caps by chosen delta_b. Zero-trip exceptional encoding per cluster exp(O(ln²n)) paid epsilon_micro, affinity exp(O(μ/L))=e^O(√n)=e^o(w), pattern/marked entropy slack absorbs. No other use Bcap=o(L). 

One-trip endpoint neighborhood moments use stopped-product trick (g=o(a) addendum) but now gbar=O(a), so bounds exp(O(gbar)) need small coefficient. All raw dominated cluster t^fixed moments uniform from delta chosen independent c_*; stopped renewal η fixed gives E t^L_R≤exp(C(R+R_e)), R_e=R0+1=O(gbar) with constant C_R depending d,delta. Random rank R=2(i+j)+B_ij+2 raw MICRO renewal exponential moment choose sufficiently large FIXED exponent to dominate C r, yields exp(O(i+j+gbar)); constants independent c_* because zeta→0. Short mixed positive expansion prefactor2^R0 R0²=exp(Ogbar). Thus total endpoint excess estimates as previous, now explicit bound
   ≤C exp(C_E gbar) [sqrt(z0)+sqrt(zeta)+sqrt(K0 z0)+tail],
for fixed C_E depending d/delta, K0=C0 ln n chosen tail via endpoint moment exp(C_Egbar). More detail:
- i+j>=1 matching cost (3z0)^{(i+j)/2} times exp(O(i+j+gbar)), sum O(exp(Cgbar) sqrt z0);
- marked-only sqrt zeta factor same;
- empty good neighborhoods: first/last R_e sizes moment exp(Cgbar), choose K0=C0 ln n large relative moment exponent to ensure tail ≤n^-2 uniformly gbar≤c_* a, paired/P defect prob≤C K0 z0+n^-2. Cauchy weighted exponential moment exp(Cgbar) gives displayed factor;
- all-good raw tilt O(zeta) exp(Cgbar).
Choose c_* further small so exp(C_E gbar)≤n^1/16 for all large n (since a=ln(n²/g)≈2 ln n when g≥1; gbar=1 otherwise, so pick c_*<1/(64 C_E) ample). z0≤C/√n, sqrt(K0 z0)=n^-1/4 polylog, thus endpoint excess n^-c for fixed c>0. Tail K0 choose fixed large C0 accounting t moments and g bound, no circular c_* requirement (C_E independent C0 except polynomial K0 factor). Normal singleton baseline exact as H/E proof (all-one-sided/no P), not multiplied by #mixed possibilities, all-normal short E-runs suppressed, defective endpoint neighborhoods rare. 

All constants can chosen sequentially: fixed d/moment gap -> t for per-event modal cap -> delta small for dominated moment -> C_R etc -> c_m from microgap -> delta_b small vs C_B -> c_* small vs crowd mean, endpoint constants, strong-history below. No reliance noise type min weight, c_* uniform local noise family.

## 5. Strong per-history trace stability at small log coefficient

For each scalar history retain own STRONG outer grouping at G_large=ceil(C_G n/L)+2, C_G large fixed enough global second moment trace relative PSD D factor. Raw iid occupied rate r=Theta(zeta), long gap probability≥exp(-C_S gbar) because r G_large=O(gbar). Thus strong single-history raw cluster cap
   K_large=ceil(exp(C_S' gbar) O(ln²n))
w.h.p: geometric occupied-block cluster count tail with success exp(-C_S gbar), union polynomial, raw max count ln n. As gbar<=c_* a or1, choose c_* small so K_large≤n^1/4 for large n (e.g. 2 C_S' c_*<1/8, polylog absorbed; constants C_G fixed before c_*). Then log deterministic per-cluster op amplification O(K_large ln n)=o(L=√n/a). Internal microgap conditional mass moments exp(-Omega L) still valid, even marked cap fixed small ratio (per-cluster operations ≤K_large controls all op). Between strong clusters fresh C_G n global gap, relative trace variance PSD purity D times poly^{K_large} =D exp(o n), paid exp(-c C_G n), choose C_G as prior fixed. Thus every retained single history synthetic normalized mass mean1, variance exp(-Omega L) conditional occupied gate data. This supplies weighted trace center for small-pair-gap H/E proof, scalar extra regularity count property loss o1. No assumption pair union strong clusters bounded.

Combine q-centered synthetic purity n^-c, trace center, actual same-label matched Stinespring O(sqrt(Mp²)), residual physical near ideal O(nLp). Actual suffix CP light trace-close s_g I/q polynomial. Actual independent prefix via uniform-depth resolvent comparison tree: lambda=n^1/8, r_s=n^1/16, guard ratio g/√lambda≤c_* a/n^1/16→0, np=g/n→0, resolvent tail exponent sqrt(n/p)≫n, entropy O(n^1/8 a lnln n)=o(w). CP clipping and effect smoothing full diamond upper exact Gaussian. Matching lower prior universal quenched-count lower n²p=o(a^1.5) includes all g<=c_*a, or same actual heavy scalar rank using strong single-history mass property. Output tau closeness Mp²=O(1/n), uniform comparator. This completes small fixed log-coefficient boundary candidate.

No statement for all g~a coefficients or fixed beta<2. Sharp Gram rate itself may aid later, but current endpoint constants and strong-history mass cap require c_* small. Historical priority unconfirmed; block dephasing inequality credited standard relative entropy/robustness argument.
