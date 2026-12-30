# Full Gram critical profile for n²p=o(sqrt(log n))

Quantitative candidate extension of R72_GENERAL_CPTP_GRAM_BETA_TWO_ARBITRARY_COEFFICIENT_DEC28.md (pending root signoff on base; root inspected main H/E proof and adversarial checks separately). Same fixed d, homogeneous arbitrary CPTP N_n, Choi impurity p, arbitrary relative Choi weights, stationary exact2design periodic full brickwork, canonical ideal Gram correction kappa_n. Now allow g_n=n²p unbounded with
   g_n=o(sqrt(a)), a=ln1/p=Theta(ln n).
This includes every fixed coefficient beta=2 and slowly stronger noise n²p growing o(sqrt ln n). Cases bounded g use base bounded-c proof; below focus g→infty (or gbar=max(1,g)). At tuning M[H(J_N)-p kappa_n]=lnq+z w+o(w), all best/restart/tau half diamond distances exact Gaussian Phi(-z/sqrt(2ln d)), if quantitative checks pass. No g~sqrt ln or fixed beta<2 claim, no historical priority.

All actual/synthetic controlled Kraus and finite Gram constructions unchanged; only parameter-dependent constants in signed H/E endpoint moment proof and single-history trace cap need track. This addendum supplies explicit estimates.

## 1. Scalar pattern, Gram and small outer gap choices

L even ~sqrt n microblock, m=nL, zeta=mp=Theta(g/sqrt n), z0~zeta→0. mu~n/a, w=sqrt(n a). Crowded marked P count E B<=C mu mp=O(g sqrt n/a). Choose
   b_bad=ceil(sqrt n *sqrt(g+1)/a^(3/4)).
Then E B/b_bad=O(sqrt(g)/a^.25)=o1, and b_bad ln M/w=O(sqrt(g+1)/a^.25)=o1, b_bad=o(sqrt n). Pattern count exp(O(b_bad ln M)), retain surprise r_n=o(w)≫log count, light margin b_n=o(w)≫r_n+b_bad+mu/L+lnn. Marked raw spacetime isolation at R=L: triple expected O(mu(npR)^2)=O(g²/a)=o1, near spatial pair O(mu pR²)=O(g/a)=o1. No new entropy overhead. Scalar raw assigned corrected info CLT: Gram finite rate μ ln n/√n=O√n=o(w), omitted crowded loggamma expectation O(μmp)=O(g√n/a)=o(w), all no-weight-floor constants. Actual matched HS discrepancy O(Mp²)=O(g/(n a)) polynomial, residual O(mp)=O(g/√n), output tau closeness as prior. All count and modal rotations exact.

Fix small constant delta>0 (depending d and moment exponent t below), choose small outer gap physical length
    G_blocks=ceil(delta n/(gbar L))+2, gbar=max(1,g),
so remaining fresh ideal rows after boundary row allocation ≳delta n/gbar. This is ≫sqrt n, and gap moment E error eps=e^-c n/gbar, c>0 fixed from delta and local gap. For deterministic per-history raw density cap K=C_K ln n, any interval of 2K G_blocks microblocks has physical candidate slots O(K delta n²/gbar + K nL). Unordered K extra anchors gives
  P[density violation]≤mu [C' delta (g/gbar)+O(g/sqrt n)]^K=o1
choose delta small and C_K large. Pair outer cluster size≤2K as prior. Inner microgap error epsilon_micro=e^-Omega sqrt n paid op cap poly^O(K)=exp(O(ln² n)), independent gbar. Normal all-one-sided outer internally averaged covariance bistochastic via exact allocated firstdesign rows unchanged. 

## 2. Signed path errors with growing mixed-run cutoff

Let B_n=exp(O(K ln n))=exp(O(ln² n)) bound every averaged small outer cluster covariance op norm (HS, trace, infinity). Remaining ideal gap T=H+E, eps=e^-c n/gbar. For E-run length l≥2, diagonal coefficients ≤B_n^l eps^(l-1), choose delta_gap=e^-c' n/gbar (fixed smaller c') so ≤delta_gap^l. Mixed scaled factors |rs|,(q−1)|sr| ≤min(2^(l−1)B_n^l, sqrt q eps^(l−1) B_n^l) exactly previous. Choose
   R0=ceil(C_R gbar)
large fixed C_R (depends d,c). For l>R0, sqrt q eps^(l-1) B_n^l ≤delta_gap^l because ln B_n ≪n/gbar and l n/gbar≫n. Short mixed bound
   B_*=2^R0 B_n^(R0+1)=exp(O(gbar ln² n))=exp(o(sqrt n)).
All-normal E-run endpoints still trace/uniform annihilation, scaled mixed≤diagonal delta^l. Thus only two short defective mixed endpoints at one-roundtrip matter, same path partition proof:
- higher trips sum exp(C b_bad)(1+2delta_gap)^m times (m^4 B_*²/q)^ell≥2, exp(-Omega n)/q;
- one-trip with any diagonal E-run, long or all-normal mixed run suppressed delta_gap times exp(O(gbar ln²n)+C b_bad) poly/q=superpoly/q (n/gbar ≫ ln²n*gbar+b_bad);
- outside BAD singleton c≤epsilon_micro, pays endpoint cap B_*²=exp(o sqrt n) and exp(C b_bad)=exp(o sqrt n), so superpoly/q;
- zero-trip E-run exceptions each cluster cost delta_gap or epsilon_micro, encoding (CM)^O(K)=exp(O(ln²n)) paid, surviving paired affinity exp(O(mu/L)) paid margin. All exact signed absolute expansion as base. R0 growing appears only short mixed endpoint count/factors handled quantitatively next.

## 3. Uniform dominated cluster moments with growing neighborhood length R_e=R0+1

Same scalar coupling: F conditional free hard-core site prob≤z0 even given arbitrary other occupancies, sequential uniforms give dominated iid Ftilde Bern(z0) independent H raw counts. Dominated union Y_i=K_H,i+Ftilde_i iid, occupied positive rate O(zeta), short outer gap continuation rho_u≤C zeta G_blocks=O(delta+g/sqrt n). Choose FIXED t>1 depending d to absorb all per-raw-event modal cap & marked factor (not R0). Occupied positive count tilted moment E t^kY|positive=t^k+O_k(zeta) for any fixed k. Choose delta small enough rho_u E t^{32Y}|positive<1/2 uniformly large n, so dominated cluster sizes S_i iid with E t^(k S)≤C_{d,t,k} for all required fixed k≤32, constants independent g. H-containing cluster probability≥1/3, iid flags (correlated sizes okay), negative-binomial stop J_M has tail<=e^-c j for j>=C M uniform.

Let R_e=R0+1=O(gbar). Same geometric domination proof: any neighborhood of ≤R_e consecutive actual short outer clusters starting at first raw mark rank≤R from boundary contained in at most R_e distinct dominated clusters among first J_(R+R_e+2). Actual clusters subset dominating; H-containing earlier indices count ≤R+R_e+1; merged multiple actual clusters count once, skipped F-only handled stop. For deterministic R, define L_R^± maximal total raw marks in such endpoint neighborhood. Quantify previous top-size moment:
   E t^(k L_R) <=1+sum_(r=1..R_e) C_t^(r/2) sum_(j>=r) binom(j-1,r-1) Pr[J_M>=j]^1/2.
Here C_t bound E t^(2k S) fixed, distinct iid size product Cauchy with stopping event. Bound binom<= (j+1)^{R_e}; for j≤C M sum ≤(C M+1)^(R_e+1); for larger j exponential stop tail, sum j^{R_e} e^-cj≤C^{R_e+1}(R_e+1)! =exp(O(R_e ln(R_e+1))). Summing r and constants yields
   E t^(k L_R) <= exp[O(R_e ln(R+R_e+2))],
for fixed k up to needed8/16, uniform g,n. This is NOT t^{R_e} requirement on one cluster, moments of distinct sizes multiplied; gamma chosen via fixed t only.

Random rank ceiling R=2(i+j)+B_ij+2 from raw H marked renewal before/after matched free endpoint marks. E exp(B_ij)≤(1+Czeta)^(i+j+2) via Cauchy raw MICRO cluster renewal. Tail for R beyond O(i+j+1) exponential. Cauchy summation over r values:
  E t^(k L_R) <=sum_r Pr(R>=r)^1/2 [E t^(2k L_r)]^1/2
                <=exp[O(R_e ln(R_e+i+j+2))].
For clarity tail part r>C(i+j+1) use (A+s)^{O(R_e)}≤2^O(R_e)(A^O(R_e)+s^O(R_e)), sum s^k exp(-cs)≤C^k k!, same bound; initial range length O(i+j). Reverse and joint left+right moments by Cauchy with higher fixed exponents, within t^32 choice. No independence of rank ceiling or directions.

## 4. Quantitative one-trip endpoint penalty polynomial-small

All signed mixed scaled endpoint absolute coefficients for short E-run length≤R0 after averaging scalar mode labels conditional occupied counts/gates are bounded by 2^R0 t^S (S raw mark count in constituent outer clusters), distinct endpoint products multiply, as base positive path expansion E=T−H. Number possible short lengths R0 per endpoint; fixed-mode uniform normal singleton cap1, all-normal E-runs negligible. New prefactors 4^R0 R0²=exp(O(gbar))=n^o1.

Positive excess cases in base proof:
(i) At least one BAD; i+j>=1 paired H free marks in good outer prefix/suffix. Matching window probability conditional H,P≤(3z0)^(i+j). Raw marked prefix/suffix Bpre+Bpost≤B_ij. Entire endpoint coefficient after modal averaging (drop light for rare cases) bounded prefactor exp(O(gbar)) t^(i+j+B_ij) t^(L_R^++L_R^−), R=2(i+j)+B_ij+2. Cauchy with matching-bound raw B moment and above neighborhood moment:
   average sum <= exp(O(gbar)) sum_(s=i+j>=1) (s+1) (C sqrt z0)^s
                exp[O(gbar ln(gbar+s+2))] (1+Czeta)^((s+2)/2)
               = exp(O(gbar ln(gbar+2))) sqrt z0
               = n^(-1/4+o(1)).
To justify geometric sum: ratio (gbar+s+3)^{C gbar}/(gbar+s+2)^{C gbar}≤e^C, s+1 ratio≤2, sqrt z0→0. gbar ln(gbar+2)=o(ln n) since g=o√ln.
(ii) i=j=0 but marked good neighborhood nonempty: B_00≥1, raw renewal E[1_B>=1 t^{2B}]≤C(E t^{2B}−1)=O(zeta), Cauchy with endpoint neighborhood moment exp(O(gbar ln gbar)), prefactor n^o, gives n^-1/4+o.
(iii) Empty good endpoint neighborhoods: entry/exit runs confined first/last R_e actual outer clusters. If all NORMAL, E-runs suppressed, singleton normal caps1 baseline selected. Defect event P or paired microcluster anywhere in neighborhoods. Deterministic R=1 total neighborhood size exponential moment exp(O(gbar ln gbar))=n^o. With K0=C0 ln n, Markov size>K0 ≤n^-c+o. If size≤K0, paired microcluster implies H free among first K0 occupied blocks with F ±1 probability≤3z0 each; P marked among first K0 H occupied raw blocks probability O(K0 zeta) by positive-count multi & adjacent raw gaps. Last mirror. So defect prob≤C K0 zeta+n^-c+o =n^-1/2+o. Coefficient weighted by t^(neigh sizes), Cauchy higher moment n^o gives n^-1/4+o, plus n^o prefactors. Normal baseline kept exact, not multiplied by R0 choices.
(iv) No BAD: all H free marks paired, conditional (3z0)^k, all endpoint raw marks≤2k+B, coefficient exp(O(gbar)) times poly(k+B) t^(2k+B). Raw MICRO renewal with per free weight C z0, crowded t'^B, mean O(zeta), finite truncation, geometric sum O(zeta), prefactor n^o. 

Thus weighted one-roundtrip excess ≤n^-1/4+o (plus error tails), all others paid. Synthetic weighted q-centered purity polynomial-small once trace center established. No uniform C^K or uncontrolled R0 constants; explicit exp(O(g ln g)) accommodates g=o√ln.

## 5. Strong SINGLE-history trace-center regularity

As base bounded-c note, extra scalar requirement on each history individually for per-history mass (not pair union): outer grouping at STRONG gap G_large=ceil(C_G n/L)+2 (C_G large enough for PSD D relative variance). Raw scalar marginal exact iid counts K_i Bin(m,p); occupied rate r=Theta(g/sqrt n). Probability gap>G_large among raw occupied blocks is (1-r)^G_large >=exp(-C' gbar), since r→0 and r G_large=O(gbar). Thus geometric occupied-block clusters have success≥theta=e^-C'gbar. Number occupied blocks per cluster exceeds C theta^-1 ln n with probability≤n^-C from geometric tail, union polynomial anchors. Max raw count per positive block ≤C ln n w.h.p by binomial tail (zeta=o1) across polynomial N. Hence each strong SINGLE-history cluster total raw marks≤
   K_large=ceil(e^(C' gbar) O(ln² n))=n^o(1)
w.h.p because g=o√ln n. Retain this scalar count property, total loss o1, weight/indicator independent unoccupied gates. Pair small-cluster proof above unaffected (may drop restriction in positive sums).

For fixed retained single history, strong outer clusters have ≤K_large raw operations, conditioned free modes cap polynomial each, total op/HS amplification exp(O(K_large ln n))=exp(n^o1)≪exp(c sqrt n). Thus internal microgap mass Lemma A extends uniformly, marked ≤2 disjoint as before, E cluster mass1 and second1+exp(-Omega sqrt n). Between strong outer clusters ≥C_G n fresh ideal rows, relative trace variance for PSD previous state ≤poly^{K_large} D m² (Haar denominator q or moment error), exp(-Omega n) choosing C_G large fixed. Independent cluster gates yield whole synthetic per-history mass E1, variance exp(-Omega sqrt n) after polynomial many steps, conditional occupied data. Weighted Cauchy trace center exact as prior. Therefore actual suffix CP light Choi trace error n^-c in probability after weighted purity, matched actual/synthetic O(sqrt(Mp²)), residual physically retained near ideal O(mp).

## 6. Actual prefix resolver and full result

Use root-confirmed uniform-depth resolvent plus arbitrary-u comparison tree. Previous auxiliary resolver stated f=1/g bounded below, but its param checks only need r_s Gmix/m0→0. With lambda=n^1/8 expected noise/block, r_s=√lambda=n^1/16 separated samples, m0=lambda/(np), Gmix=C n, guard fraction O(g/√lambda)→0 for g=o√ln; holes O(r_s p)→0. Binomial typical k≤3lambda, discard by cap, trace high-tail gain g_gain~n^1/16, tree r_tree≤lnln n, entropy O(n^1/8 a lnln n)=o(w). Imported resolvent λmax Z tail D exp[-c (np)^1/2/p]=D exp[-c sqrt(n/p)] negligible since np=g/n→0, uniform depth. Thus actual PSD trace polynomial-small witness smoothing unchanged even f→0 slowly. Reserve actual prefix independent suffix with entropy cost o(w), scalar CLT same z, CP clip/effect dominance gives full half diamond upper1-s_g+o. Matching Gaussian lower from R72_GENERAL_CPTP_QUENCHED_COUNT_GAUSSIAN_LOWER_DEC28.md (n²p=o(a^1.5), covers this), or same selected heavy rank with strong single-history scalar regularity. Output tau closeness uniform Mp²→0. 

This completes quantitative candidate full critical profile n²p=o(sqrt a) if arbitrary bounded-c H/E base and these growing R estimates audit. Boundary g~sqrt a not claimed: raw crowded pattern entropy cost and marked temporal triple bound no longer vanish relative profile. Fixed beta<2 remains open. No historical claim.
