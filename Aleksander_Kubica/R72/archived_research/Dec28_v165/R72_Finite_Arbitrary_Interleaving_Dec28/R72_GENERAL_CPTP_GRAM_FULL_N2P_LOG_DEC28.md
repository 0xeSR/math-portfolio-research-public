# Full canonical Gram critical profile for n²p=o(log n)

Quantitative candidate strengthening of R72_GENERAL_CPTP_GRAM_FULL_N2P_SQRTLOG_DEC28.md and arbitrary bounded coefficient H/E proof. Same arbitrary homogeneous local CPTP noise N_n (fixed d, normalized Choi impurity p, arbitrary relative eigenweights), stationary independent exact2design gates periodic 1D full brickwork, canonical ideal Gram correction kappa_n. Now
   g=n²p=o(a),  a=ln1/p=Theta(ln n).
Includes all fixed beta=2 coefficients and slowly stronger g=o(log n), not g~log n or any fixed beta<2. At corrected supplied entropy M[H(J_N)-p kappa_n]=lnq+z w+o(w), all best/restart/tau half diamond distances exact Gaussian Phi(-z/sqrt(2ln d)). Pending independent audit of base H/E + this quantitative addendum. Two improvements over sqrt-log: adaptive microblock length sqrt(n/gbar), and TOP endpoint-neighbor moment via stopped PRODUCT renewal (no g ln g loss).

## 1. Adaptive microblock parameters, scalar patterns, Gram rate

Let gbar=max(1,g), L even nearest sqrt(n/gbar). Thus L→infty, L=o(n), L=n^1/2 polylog^-O(1), zeta=mp=nL p=Theta(g/sqrt(n gbar))<=C sqrt(gbar/n), z0~zeta. μ~n/a,w=sqrt(n a). Uniform weighted ideal Gram rates previous (valid ANY even L=o(n)):
- temporal infinite correction difference O(log L/L);
- finite spatial difference O(L/n+h(CL/n))=O((L/n)ln n);
so total mean Gram error divided w ≤C[μ ln n/(L w)+μ L ln n/(n w)] =O(sqrt(gbar/a)+L/w)=o1. No need L~sqrt n; temporal/spatial proof uses finite-speed boundary and cross-affinity, constants uniform r weights as prior. ETrG²=O(m) uniform, modal log moment Oμ. Corrected scalar information CLT still binary raw count minus isolated loggamma, omitted crowd correction O(μmp)=O(sqrt(n gbar)/a)=o(w).

Expected crowded raw count B<=C μmp≤C sqrt(n gbar)/a. Choose
   b_bad=ceil(sqrt n *gbar^(1/4)/a^(3/4)).
Then E B/b_bad≤C(gbar/a)^.25=o1, b_bad lnM/w=O((gbar/a)^.25)=o1, and b_bad/L=O((gbar/a)^.75)=o1. Thus scalar exact P pattern log count o(w), surprise r_n=o(w), light slack b_n=o(w)≫r_n+b_bad+mu/L+lnn. Note mu/L=O(sqrt(n gbar)/a)=o(w). Marked raw spacetime isolation at scale R=L: triple expected ≤C μ(np L)^2=O(g²/(gbar a))=O(gbar/a)=o1, near spatial pair expected O(μ p L²)=O(g/(gbar a))=O(1/a). Marked clusters ≤2 disjoint support cones, conditions scalar. All actual/synth controlled rotation, hard-core conditional locations, covariance mass lemmas, weighted affinity unchanged. Matched HS discrepancy O(Mp²)=O(g/(n a)) polynomial; residual actual diamond O(nL p)=O(sqrt(gbar/n)), vanish. Output tau close uniform.

Choose small outer gap G_blocks=ceil(delta n/(gbar L))+2 ~delta L+2 (delta fixed small depending d moment exponents). Physical clean gap ≥delta n/gbar−O(1) rows. Deterministic per-history raw density cap K=C_K ln n via unordered anchor count
  P[violation]≤mu [C' delta (g/gbar)+O(nL p)]^K=o1
choose delta small. Pair outer size≤2K, internal op cap poly^K=exp(O(ln² n))=exp(o(L)), so epsilon_micro=e^-Omega(L) in all conditional microgap mass/overlap lemmas, even adaptive L. Marked factor exp(C b_bad)=exp(o(L)), paid. 

## 2. Signed H/E path parameter checks

Boundary full1design rows allocated as base, normal outer averaged covariance bistochastic exact. Remaining outer gap T=H+E with eps=e^-c n/gbar. Set R0=ceil(C_R gbar) for long mixed-run suppression, delta_gap=e^-c' n/gbar. Each averaged small cluster norm B_n=exp(O(K ln n))=exp(O(ln² n)). Short mixed cap B_*=2^R0 B_n^(R0+1)=exp(O(gbar ln² n))=exp(o(L)) because gbar=o(a)=o ln n. All signed segment exact coefficient bounds unchanged:
diagonal E-run length l≥2 cost≤delta_gap^l; mixed scaled |rs|,(q−1)|sr|≤min(2^(l−1)B_n^l,sqrt q eps^(l−1)B_n^l); l>R0 ≤delta_gap^l; ALL-normal E-run trace/uniform annihilation mixed equals ±scalar(/q) so suppressed. 
Higher paths q^-2 times exp(o n) as prior; one-trip diagonal/long/all-normal E-runs suppressed delta_gap, outside BAD singleton epsilon_micro=e^-c L pays B_*² exp(Cb_bad)=exp(o L). Zero-trip exceptional cluster encodings exp(O(K ln n)) paid epsilon_micro; affinity exp(O(mu/L)) paid margin. Thus only two short defective mixed runs at one-trip endpoints need new moment estimate, with R_e=R0+1=O(gbar) possibly growing.

## 3. Stopped PRODUCT moment for top endpoint-neighbor cluster sizes

Same exact scalar coupling H raw iid counts K_i plus F free hard-core occupancy dominated pointwise by independent Bernoulli z0 even conditional past, hence dominated iid Y_i=K_i+Ftilde_i. Positive rate O(zeta), small outer continuation rho_u≤C zeta G_blocks=O(delta+zeta), choose delta small after fixed per-event cap t. Positive count tilted E t^kY|positive=t^k+O_k(zeta), so dominated cluster raw sizes S_j iid with uniform E t^{k S} finite for fixed exponents k≤32 needed below. H-containing cluster flags iid prob≥1/3, correlated sizes allowed. J_M index of M-th H-containing cluster.

Previous geometric domination unchanged: ANY neighborhood of ≤R_e consecutive actual outer clusters starting with raw union rank ≤R from boundary contained in ≤R_e DISTINCT dominating clusters before J_M with M=R+R_e+2 (each H-containing earlier corresponds actual H mark before start or selected actual cluster; merged clusters count once, skipped F-only handled stop). Thus endpoint-neighborhood size L_R^±≤sum of top ≤R_e dominated cluster sizes up to J_M, finite extension. 

NEW moment trick avoids combinatorial factorial growth in R_e. For fixed k choose small constant eta∈(0,1) independent g,n (depends t,k) such that eta E t^{k S}≤1/6 uniformly. Let W_j=1+eta t^{k S_j}. Product over j<=J_M includes positive term for any selected subset of ≤R_e distinct clusters, coefficient eta^r≥eta^{R_e}; hence
   t^(k L_R^+) <=eta^(-R_e) prod_(j<=J_M) W_j.
Taking expectation of stopped product via iid renewal cycles up to H-containing success:
   A=E[W 1_H], B=E[W 1_noH]≤2/3+eta E t^{kS}≤5/6,
   E prod_(j<=J_M) W_j = [A/(1-B)]^M.
Proof one cycle zero or more no-H failures then H success, sum B^l A exactly by independent cluster draws, M cycles independent renewal. H flags may correlate sizes, accounted A,B. A bounded fixed, denominator≥1/6. Therefore
    E t^(k L_R^+) <=exp[O(R+R_e)],
uniform n,g for each fixed k, no R_e log R_e. Reverse identical using reversed dominated iid process; left/right need not independent, Cauchy higher fixed exponents handles sum.

For random rank ceiling R=2(i+j)+B_ij+2 from raw H marked MICRO renewal (same as prior), need uniform exponential moment with exponent from previous bound. Choose fixed u>0 sufficiently large. Raw renewal at parameter exp(u) gives
   E exp(u B_ij)≤(1+C_u zeta)^(i+j+2)
via Cauchy using exp(2u) one-side cycles; C_u finite fixed, zeta→0, no need uniform over u. Then
 E t^(k L_R^+) <=sum_{r>=1} Pr(R>=r)^1/2 (E t^(2k L_r^+))^1/2
                 <=sum_r Pr(R>=r)^1/2 exp(C(r+R_e)).
For r≤2(i+j)+2 trivial P≤1, partial sum exp(O(i+j+R_e)); for larger tail Markov exp[-u(r−2(i+j)−2)] (1+C_u zeta)^(i+j+2), choose u>2C+2 so summable, same bound. Thus random ceiling moments
   E t^(k L_R^±) ≤exp[O(i+j+R_e)],
and joint left+right via Cauchy, fixed exponents within previous t^32 budget. No independence of stops/ceilings/sizes/directions asserted.

## 4. Endpoint penalty with new exponential-in-g moments

Same positive endpoint mode average per short E-run 2^R0 t0^S, distinct product, #lengths R0². Prefactors exp(O(R0))=exp(O(gbar))=n^o because gbar=o ln n. No t^R0 per cluster, absorbed only prefix scalar constants. 
At least one BAD and i+j>=1 good paired H prefix/suffix: conditional matching (3z0)^(i+j), Bpre+Bpost≤B_ij, raw ceiling R=2(i+j)+B+2, coefficient average by Cauchy and new moment ≤
  exp(O(gbar)) (C sqrt z0)^(i+j) exp(O(i+j+gbar))(1+Czeta)^((i+j+2)/2).
Sum all i+j>=1 geometric with multiplicity (s+1) gives exp(O(gbar)) sqrt z0=n^-1/4+o. Marked-only i=j0 raw B>=1 first factor sqrt of O(zeta) (tilted excess), second moment exp(O(R_e)), penalty n^-1/4+o. 
Empty good endpoint neighborhoods: first/last R_e actual outer clusters, if all NORMAL no short E-run allowed (suppressed), singleton mixed caps1 baseline selected. Neighborhood size fixed R=1 exp moment exp(O(gbar))=n^o. K0=C ln n gives tail n^-c+o; if ≤K0, paired/P defect probability O(K0 z0) by first/last K0 H raw occupied and conditional opposite ±1, raw multi/gap crowd probability. Weighted coefficient Cauchy exp(O(gbar)) sqrt(defect prob)=n^-1/4+o. 
No BAD all H matched, total raw marks≤2k+B, endpoint cap exp(O(gbar)) constant^size, scalar matching (3z0)^k and raw MICRO-cluster product weight gives O(zeta) ×n^o. All one-trip excess polynomial-small, q baseline selected mass preserved. Diagonal E and outside BAD terms already suppressed. 

## 5. Strong single-history trace center and complete upgrade

Extra scalar single-history strong outer grouping gap G_large=ceil(C_G n/L)+2, C_G large fixed. Raw occupancy positive probability r=Theta(zeta). Success gap>G_large ≥exp(-C gbar), since r G_large=O(gbar), r=o1. Occupied-block cluster count geometric success; union all polynomial anchors gives max ≤C exp(C gbar) ln n w.h.p; raw max count per block ≤C ln n w.h.p. Hence strong per-history cluster raw total cap K_large=exp(O(gbar)) ln²n=n^o. Retain scalar count condition, loss o1 independent gates. Internal mass moments with adaptive L require log op cap O(K_large ln n)=n^o≪L=n^1/2 polylog^-O(1), so epsilon_micro=e^-Omega(L) uniform; marked cap b_bad=o(L). Between strong clusters C_G n fresh ideal, PSD trace variance relative factor D poly^{K_large} paid exp(-c C_G n). Per-history synthetic trace E1, variance exp(-Omega L), weighted Cauchy centers synthetic light. Actual matched comparison + residual physically kept yields actual CP light Choi trace error polynomial-small.

Actual independent prefix uniform-depth resolvent comparison tree: lambda=n^1/8, r_s=n^1/16, guard ratio g/√lambda→0, p samples holes negligible. np=g/n→0, resolvent tail exp(-c sqrt(n/p))≫D. Entropy O(n^1/8 a lnln n)=o(w), so actual CP clipping/effect witness operational upgrade remains. Scalar light mass CLT and heavy lower (prior quenched-count lower covers g=o(a^1.5), or same strong scalar history mass argument) complete exact Gaussian. Output tau closeness Mp²=O(g/(n a))→0. 

Remaining boundary g~a~lnn: adaptive micro L at entropy/finite-time correction tradeoff and raw marked triple bound cease o1, crowded pattern log cost not o(w). New entropy accounting or geometry needed. No claim g=Theta(log n) or beta<2. Historical priority unconfirmed.
