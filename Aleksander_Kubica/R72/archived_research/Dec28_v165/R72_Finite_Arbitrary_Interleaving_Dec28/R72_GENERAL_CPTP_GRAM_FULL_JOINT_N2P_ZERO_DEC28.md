# Full general CPTP critical profile whenever n²p→0 with a=Theta(log n)

Candidate extension of root-audited beta>2 full profile and near-beta2 note. Same fixed d, arbitrary homogeneous CPTP N_n, normalized Choi impurity p (arbitrary relative Choi eigenweights/no floor), stationary independent exact2design gates on periodic 1D full brickwork, canonical n-dependent Gram correction kappa_n. Assume
   p=1/(n² f_n), f_n→infinity, a=ln1/p=Theta(ln n).
In particular f may diverge arbitrarily slowly, e.g. log log log n; no fixed polynomial exponent gap or ln f≫sqrt ln n. If f grows polynomially this includes prior beta>2 regime (bounded a/ln n). At tuning M[H(J_N)-p kappa_n]=lnq+z sqrt(n a)+o(sqrt(n a)), all three complete half diamond distances converge in probability to Phi(-z/sqrt(2ln d)). No f bounded (beta=2) claim. Pending independent audit. New step removes uniform C^K endpoint average by exact raw union-cluster tail bounds and anchored renewal Cauchy, giving O(f^-1/2) baseline penalty. Use separate actual prefix resolver for any diverging log trace from R72_SUBPOLYNOMIAL_TRACE_PREFIX_RESOLVER_ANY_U_DEC28.md (root-confirmed imported resolvent; this new resolver audit pending).

## 1. Uniform non-endpoint parts (all previous exact constructions)

Use L~sqrt n microblocks, m=nL, zeta=mp=Theta(1/(sqrt n f)), z0=mp/(1-p)~zeta, G_blocks~C_G n/L, z_big=(G_blocks+1) z0=Theta(1/f). All beta>2 proof scalar crowded P, hard-core free occupancy, controlled actual/synthetic global Kraus rotation, weighted Gram info CLT, heavy rank etc unchanged. b_bad=sqrt n/ln^.75 n, P expectation O(sqrt n/(a f)) ≪b_bad, log pattern count o(w), P spatial pair/triple at sqrt n scale O(1/(a f)), O(1/(a f²)), vanish. Surprise/slack r_n,b_n as prior, b≫r+Bcap+mu/L+ln n, possible. Global matched actual/synthetic HS discrepancy O(Mp²)=O(1/(n a f)) polynomial-small independent r_min. Residual local adjusted noise O(nL p)=O(1/(sqrt n f)) diamond. Scalar omitted pattern/history mass o1, no required polynomial rate for that.

Outer density cap K=ceil(4 ln n / ln f) (increase to≥2); f→∞ ensures K=O(ln n), possibly grows; unordered raw triple counting
  P[density violation] <= M p binom(C K n²,K) p^K <=mu (C'/f)^K=o1,
since M polynomial and mu~n/a. If f polynomial bigger choose fixed K large as needed; displayed ceil with 4 ensures K ln f≥4 ln n, constants C'^K=exp(o(ln n)). Pair union cluster size≤2K by pigeonhole exactly prior. Internal free/marked raw operations ≤2K, polynomial op cap per mark, total log cap O(K ln n)=O(ln² n)=o(sqrt n); hence microgap mass stability and relative scalar overlap errors epsilon=exp(-Omega sqrt n) unchanged. Marked cap b_bad=o(sqrt n). Outer n-scale fresh moment replacement amplification total free marks O(mu), log cap O(mu ln n)=O(n), choose C_G large; marked exp(o sqrt n). All zero-roundtrip residual exceptional encodings (CM)^O(K) paid epsilon, affinity exp(O(mu/L)) paid slack, no issue. Higher roundtrips integrate diagonal mass/overlap moments, endpoint poly^O(K) times q^-2 still exponential. One-trip terms with BAD outer cluster outside endpoints still epsilon exp(O(b_bad)) poly^O(K)/q superpoly. Synthetic single history mass concentration Lemma A and n-scale outer mixers valid growing K, PSD purity relative factor D paid outer gap. Heavy lower unchanged.

Only difference from near-beta note: do NOT use uniform endpoint modal factor C^{O(K)} times z_big. Replace Section6 endpoint positive average by following size-sensitive proof. All conditional gates/light weights handled same: one-trip outside matched diagonal c factors bounded by exp(C B_prefix+CB_suffix), middle d factors avg≤1+epsilon, outside BAD terms dropped; endpoint numerator ≤r_a/r_b. For distinct endpoint clusters conditional scalar occupations and all gates, averaging mode labels gives
   E_modes r_a,i <=t0^(S_i), E_modes r_b,j<=t0^(S_j),
   E_modes r_a,i r_b,j <=t0^(S_i+S_j) (i!=j),
for fixed t0>1 depending only d, S_i raw union mark count in exact outer cluster. Reason each free normalized modal ensemble weighted input/output effects≤d I, each marked Ehat likewise, independently composing ≤S_i such CP maps per history gives effect cap≤d^S_i. r_a=tr(F_A F_B), r_b=tr(Y_A Y_B), average over independent H,F modes yields bound d^(2 S_i) (absorb constant t0). Different clusters use disjoint modal choices, multiply. Marked common CP maps fixed gates no extra randomness. Only retained regular pairs use this bound; after bounding by positive occupancy functions, may drop regularity. Normal SIMPLE bad outer endpoint exact r_a/r_b=1 (one free mark/no P); baseline kept on selected light pairs, all positive excess averaged dropping light. No same-index endpoint square needed.

## 2. Raw union chain size lemma, any boundary anchor rank

Scalar pair generation: choose raw P with w_P; independently H,F conditional free hard-core occupancy law. H raw block count marginal iid Bin(m,p): P specifies exact marked counts/locations, free occupancy law exactly conditional original raw counts, modal labels irrelevant. Same F. Raw union marks can be represented as ALL H raw marks (including common P) plus F FREE marks (P already counted). Conditional P and full H raw occupancy/locations, joint F free occupation of k distinct specified indices≤z0^k, irrespective H. Symmetric represent using F raw plus H free. 

For direction from left, let anchor be ell-th OCCUPIED raw block of H, if exists (not ell-th raw mark). Conditional its index i and any preceding raw history determining this index, its positive count has law Bin(m,p)|>=1 and subsequent H raw counts iid original; revealing rank-stopping position does not condition future. Define S_{H,ell}^+ number raw union marks in FORWARD run starting at index i until first gap between occupied union indices >G_blocks (if i is inside an actual outer cluster, simply forward remainder). Include all union marks at i. If anchor absent S=0. Similarly F anchors, and backward run from ell-th occupied from right.

Claim uniform ell,n for k>=2
   Pr[S_{H,ell}^+>=k] <=C (C' z_big)^(k-1),
same all four directions. Proof: if run ≥k, can choose first k raw union marks with nondecreasing indices j1=i,j_l-j_(l-1)<=G_blocks, beginning with one H raw mark at i (if multiple union marks at i choose its H first, all same index allowed). There are <=(G_blocks+1)^(k-1) sequences of extra indices, 2^(k-1) choices ownership H raw or F free. Repeated F index impossible (one free F mark max), ignore invalid. For each fixed sequence, H requirements at future distinct indices multiplicities v_j satisfy Pr[K_j>=v_j]≤E binom(K_j,v_j)≤zeta^v_j/v_j! ≤zeta^v_j. At anchor i if needs h extra H marks beyond first, conditional positive count probability K_i>=h+1 ≤ binom(m,h+1)p^(h+1)/Pr(K_i>=1) ≤C zeta^h (h=0 use1), since Pr positive~zeta. Independent future H counts gives C zeta^(#H extras). Conditional full H,P, required distinct F free occupancy joint ≤z0^(#F extras), may zero if incompatible. Integrate conditional anchor index; no independence of F occupancy asserted. Multiply bound C(Czeta)^(k-1), sum possible sequences/assignments ≤C[C'(G+1)z0]^(k-1), claimed. Anchor condition F raw analogue and reverse direction identical. H/F common P marks counted in base raw history, so no missing duplicate assumptions.

Consequently for ANY fixed t>1 and sufficiently large n (f→∞), there are constants C_t such that uniformly ell and direction
   E t^S <=C_t,   E[t^S 1_(S>=2)]<=C_t/f.
By summing geometric tail (terms t^k(C/f)^(k-1)). Higher fixed exponent moments likewise. First union outer cluster's earliest raw block belongs one history H or F, necessarily its first occupied block, so its total size equals corresponding forward run. Thus first actual union cluster size S_first has uniform fixed-t moments and complex-event probability S_first>=2 O(1/f). Last similarly. This generalizes earlier first/last pair probability to all exponential size moments. No K in constants.

## 3. Endpoint penalty with matched prefix/suffix and random anchor ranks

Define GOOD/BAD outer clusters exactly previous proof: BAD contains some one-sided free MICROcluster; GOOD all free microclusters paired (common P only possible). On case at least one BAD outer, remaining one-trip endpoints bracket FIRST and LAST BAD (outside bad paid epsilon). Let i=# H free marks in GOOD prefix strictly before first bad, j=# H free marks in good suffix after last bad, Bpre,Bpost marked P raw counts there. All first i and last j H free windows ±1 matched F, disjoint since these are disjoint good clusters (even if all bad F-only, still distinct H marks). Conditional P,H raw counts, event E_ij implies F matches in i+j specified candidate windows: probability≤(3z0)^(i+j). Marked Bpre≤B_L^(i), Bpost≤B_R^(j), raw marked counts before (i+1)th free H cluster from left / (j+1)th from right (or all if exhausted), because good prefix has exactly first i H free etc. Define B_ij=B_L^(i)+B_R^(j). Raw renewal lemma from previous notes applies at MICRO spacing2 with zeta=mp. For every fixed t>1,
  E t^B_ij <=(1+C_t zeta)^(i+j+2)
via Cauchy of left/right separate cycle moments at t²; no left/right independence. This bound on raw H marginal unconditional, valid dropping retained restrictions for positive penalties.

The FIRST BAD outer anchor index lies after at most 2i+Bpre preceding union raw marks (good paired free contribute two each, common marked count once). Thus it is among first 2i+Bpre+1 occupied blocks of H or F (rank≤raw mark rank); its outer size is one of their forward runs. Similarly last bad size anchored among first 2j+Bpost+1 from right. Every good prefix cluster total size ≤2i+Bpre, #prefix clusters ≤i+Bpre; same suffix. For remaining one-trip endpoint sum, outside c products ≤exp(C(Bpre+Bpost))(1+epsilon)^poly. After dropping light and averaging modal endpoint products for i<j distinct, coefficient upper bounded by
   C t^(i+j+B_ij) t^(S_bad_first+S_bad_last)
with fixed t chosen large depending d: sum entry modal caps over all good prefix endpoints ≤(i+Bpre) t0^(2i+Bpre), plus first bad cap t0^S_first; similarly exit, absorb integer polynomial factors (1+B)^2≤4^B and i into t powers, outside exp(CB) likewise. No same-endpoint square: actual endpoints distinct and modal product bound valid, overcount by product of sums only after replacing each distinct term by deterministic size factor. This bound is for ENTIRE coefficient; in rare nontrivial prefix/suffix cases sufficient as excess ≤whole. Normal baseline addressed separately below.

Let random rank ceiling R_ij=2(i+j)+B_ij+2. Let S*_ij maximum of forward runs at first R_ij occupied blocks of H and F and backward runs at first R_ij from right, over available anchors, zero if none. On event E_ij, S_bad_first,S_bad_last≤S*_ij. Although R_ij depends H and P and run sizes correlated, fixed-t moments of S* polynomial in i+j:
   E t^(4 S*_ij) <=1+sum_(four directions,ell>=1) E[1_(R_ij>=ell) t^(4 S_dir,ell)]
                 <=1+C_t sum_ell Pr[R_ij>=ell]^1/2
                 <=C'_t (1+i+j).
First maximum≤sum positive terms, second Cauchy and uniform anchor eighth-power moments Section2. Last: for ell>2(i+j)+2, Markov renewal E exp(B_ij)≤(1+Czeta)^(i+j+2) gives tail min(1, exp[-ell+2(i+j)+2](1+Czeta)^(i+j+2)); summing square roots gives O(1+i+j) as zeta small. No assumption independent ceiling and run sizes.

### Nonempty matched free prefix/suffix (i+j>=1)

Use Cauchy over raw occupation pair:
 E[1_Eij t^B_ij t^(2 S*_ij)]
 <= (E[1_Eij t^(2 B_ij)])^1/2 (E t^(4 S*_ij))^1/2
 <= (3z0)^((i+j)/2) (1+Czeta)^((i+j+2)/2) C sqrt(1+i+j).
First factor conditional matching bound applies to H-only raw B_ij statistic, event E_ij necessary windows, independent mode choices. Multiply deterministic t^(i+j), sum all i,j with i+j>=1 ⇒O(sqrt z0) geometric. This is entire rare-case coefficient, so covers positive excess. No uniform C^K paid.

### No matched free prefix/suffix (i=j=0), marked prefix/suffix nonempty

Event Bpre+Bpost>=1 subset B_00>=1. Coefficient bound C t^B_00 t^(2S*_00). Cauchy first factor E[1_(B>=1) t^(2B)]≤C_t E[t^(2B)-1]=O(zeta) (integer B positive); second E t^(4S*)≤C. Thus O(sqrt zeta).

### i=j=0, Bpre=Bpost=0 (good endpoint neighborhoods empty)

No preceding/following GOOD outer cluster (each would contain matched H or P), so FIRST/LAST BAD are FIRST/LAST union outer clusters. Allowed endpoints only these. If both SIMPLE size1 free one-sided, r_a=r_b=1 exactly and outside empty; baseline coefficient≤1, kept on light-selected pair scalar mass. If at least one complex (size≥2, BAD with unmatched free), modal avg coefficient≤t^(S_first+S_last), distinct if actual trip. Uniform first/last cluster t-moments from Section2 and Cauchy imply
  E[t^(S_first+S_last) 1_complex]≤(E t^(2 S_first+2 S_last))^1/2 Pr(complex)^1/2=O(f^-1/2),
joint moment bounded by Cauchy of separate 4th exponent, complex prob≤C/f. If same first/last cluster endpoints i=j forbidden, coefficient zero; this upper overcounts harmlessly. Thus positive excess in normal neighborhood O(f^-1/2).

### No BAD outer cluster anywhere

All k H free marks matched F, conditional prob≤(3z0)^k. Total union raw marks≤2k+B_total. Entire endpoint coefficient ≤C(2k+B)^2 t^(2k+B) exp(CB) after modal averaging distinct endpoints and outside factors; zero if no marks. Absorb polynomial factors in fixed larger t powers, so expectation ≤E_raw[(C' z0)^k (t')^B 1_(k+B>=1)] times const. Infinite raw occupied-cluster renewal from ends: cluster weight W=C' z0 if free, (t')^B if crowded; mean O(zeta), finite last truncation dominated (free factor<1≤crowded tilted), product expectation sum over ell>=1 O(zeta), as prior. Thus O(zeta). No K.

Combining, total selected-pair one-trip baseline ≤selected scalar pair mass +O(f^-1/2+sqrt zeta)=selected+O(f^-1/2), since zeta=Theta(1/(sqrt n f)). All outside-BAD/middle/higher errors superpoly as previous. Note endpoint gate conditioning: middle m_A m_B and outside c expected bounds uniform fixed occupied data (no mode dependence except micro c≤1 outside), so endpoint mode averaging can be performed after internal gates, with fixed-gate constant t^size bound. Raw occupancy penalty drops light and retained restrictions only after positive decomposition; baseline remains weighted by actual selected pair mass. 

## 4. Choi error, actual physical prefix and full profile

Weighted synthetic q-centered Choi HS error ≤C f^-1/2 + superpoly; synthetic trace expectation discrepancy exp(-Omega sqrt n) as prior. Therefore E||J_Lsyn-s_g I/q||1≤C f^-1/4 +superpoly. Actual matched trace comparison O(sqrt(Mp²)) and residual O(nL p) polynomial smaller when f=n^o(1); more generally a Theta ln n f polynomial, still at worst polynomial or vanishing. For arbitrary f→∞ a Theta ln n, select deterministic trace exponent u0→∞ slowly enough so actual expected trace error / e^-u0→0; e.g. u0=(ln f)/16 when f subpoly (then Markov success). If f polynomial with bounded exponent could choose min((ln f)/16, c ln n) to also cover fixed-d tiny/matched polynomial errors; prior fixed-beta scope already handles. 

Reserve actual independent prefix via R72_SUBPOLYNOMIAL_TRACE_PREFIX_RESOLVER_ANY_U_DEC28.md, applicable f≥1, arbitrary u0→∞, entropy cost O(n^1/8 ln n lnln n)=o(w), no requirement n T(np)^2 small (uniform-depth resolvent imported). All actual CP clip/effect witnesses cap<=I and trace<=e^-u0 in probability, same complete diamond upgrade. Scalar light CLT and heavy lower from beta>2 construction uniform in growing K (normalized mass moments, global rank, output tau trace), no general actual conditional count coupling. Thus exact complete Gaussian profile for every f→∞, a Theta ln n, if above endpoint and prefix proofs pass.

Still no f bounded: raw cluster tail C/f no longer ensures vanishing first/last complexity, and deterministic per-history interval cap cannot guarantee manageable pair-union outer cluster size for global n-scale gaps. No beta=2 or stronger noise claim. No historical priority.
