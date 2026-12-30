# Joint near-β=1 extension candidate: p=o(1/(n ln²n))

December 28, 2026. This note follows the exact fixed β>1 proof in /agent_notes/R72_RESOLVENT_DISSIPATIVE_COMPLETE_BETA_ONE_DEC28.md. It extends the same entropy location to a joint regime approaching β=1 from above; no claim at p∼1/n or fixed p. All graph, dimension, noise, reference and exact-design hypotheses as that note. The prior temporal centered and ghost cluster arguments are reused with explicit modifications.

## Statement

Let p=1/(n f_n), where f_n/(ln n)²→∞ and ln f_n=o(ln n). Set a=ln(1/p)∼ln n and S=n/a. Then for t p a→c∈(0,∞), c≠2 ln d, the minimum/restart/τ complete half diamond distances all converge in probability to 1 when c<2 ln d and 0 when c>2 ln d, with exact leading entropy location 2 ln d/S(J_N). Combined with earlier fixed polynomial and ultralow-noise results this is a new near-boundary extension, not a comprehensive uniform theorem over every intermediate sequence.

## 1. Growing ghost separation and temporal regularity

Let R=n²p=n/f, L0=ceil(A ln n) with the prior fixed spectral-gap constant, and choose K=max(2,ceil(ln n/ln f)). For large n, f→∞ and R→∞ (subpolynomial f). Then

    (2+R)^(1/K) ≤ exp((ln n+O(1))/K) ≤ C f,
    p(2+R)^(1+1/K) ≤ C/f →0.

The counting factor C in the prior estimate [C(2+R)]^((1+1/K)g) is fixed and harmless since 1+1/K≤3/2. We do not need K fixed: its only combinatorial use is grouping original-event runs separated by at least K ghosts, which consumes K distinct ghosts per split and yields the deterministic bound g/K. The moment tail L0, signed-defect categories, row-multiset assignments and cluster enumeration are unchanged, with constants independent of K.

Define crowded exactly as in GHOST_CLUSTER_REFINEMENT_CHOI_BETA_ONE.md, with two same-history original events within time 2K L0. Define ρ=np K L0=O((ln n)²/(f ln f))→0. Choose δ=[ln(1/ρ)]^-1/2→0. Since f is subpolynomial, ln(1/ρ)=O(ln n), so δ S→∞. Good history requires count in [c_- S,c_+ S], with fixed 2 ln d<c_-<c<c_+, and crowded count ≤δ S.

In TEMPORAL_REGULARITY_NONUNITAL_CENTERED.md the disjoint-pair enumeration for ≥δ S crowded events gives an upper bound (C n p K L0/δ)^floor(δ S/3) now with K factor. Its log is ≤−Ω(δ S ln(δ/ρ))=−ω(S) because δ ln(δ/ρ)∼sqrt(ln(1/ρ))→∞. This remains true after forcing one location: remove at most one occupied pair involving that forced location and adjust the exponent by a relative o(1). The argument works for rate p'=p+O(p²) with the same ρ up to bounded constants. Binomial count endpoint/tail probabilities remain exp(−Ω(S)). Therefore insertion-boundary finite differences of the good indicator, actual bad Kraus trace tail, and first uniform-exit cancellation all retain exp(−Ω(S)).

## 2. Cluster estimate changes

On ghost count g<k_- there are m=O(S)=o(n) spectral events, and the depth t∼c n f/a≫n. For assignment denominator the prior estimate binom(Mloc,m)≥Mloc^m/(2 m!) follows from m²/Mloc=O(1/(a f))→0, using Mloc=nt. Also m/t=O(1/f), m/Mloc=O(p). The deterministic ghost refinement bound on lost pure-good pair clusters is

    h−c_g ≤ L_long+(1+1/K)g+d_bad/2+(5/2) C_crowd,

exactly as before, with C_crowd≤2δ S. Its proof requires no upper bound on K: split long gaps and runs separated by ≥K ghosts, all remaining consecutive originals within K L0, sliding triple contains same-history pair within 2K L0, clean overlap singleton. Counting the number of gap labels uses the long/short split at fixed L0, not K subdivisions. Restricting time profiles compatible with regular histories does not increase their unconditional uniform weight.

The crowded multiplier is exp[O(δ S ln(2+R))]=exp(o(n)); long gap n^-4 still pays R per lost pair. One-sided defect excess p(2+R)=O(1/f²)→0. Ghost weighted sum is exp[C Mloc p²(2+R)^(1+1/K)] = exp[o(S)] because Mloc p²=Θ(S p) and the product p(2+R)^(1+1/K)→0 above. Thus all no-singleton terms retain q-scaled bound q p^floor((k+l)/2) exp(o(n))=exp(−Ω(n)) with fixed entropy slack. The ghost tail g≥k_- still paid by q(Cp)^k_- = exp(−Ω(n)).

Exactly-one pure good singleton cluster previously bounded q-scaled by C^m (m/t)^h, where h=floor(Gd/2), averaged over overlap and one-sided defect weights. Since s+d+h≥floor((k+l)/2), p=1/(nf)≤1/f and m/t=O(1/f), after summation its bound is exp[O(S)] (C/f)^floor((k+l)/2) = exp(−Ω(S ln f)), stronger than exp(−Ω(S)) as f→∞. Here we no longer assert exp(−Ω(n)); not needed. At least two singleton clusters still exp(−Ω(n)). Unrestricted ghost sum exp(O(Mloc p²))=1+o(1), overlap weights exp(O(S p)), finite categories all exp(O(S)). Therefore centered true suffix Choi trace norm remains exp(−Ω(S)) in expectation, and noncentered actual Choi trace distance to I/q tends to zero using same positive dominating stochastic transfer and normalized baseline. No count-conditioned map is assumed TP.

## 3. Prefix parameters and complete operational step

Choose T=ceil(n sqrt(f)). Then

    T/(n a)∼sqrt(f)/a→∞,
    T/t=O(a/sqrt(f))→0,
    npT∼n/sqrt(f)→∞ (subpolynomial f),
    np=1/f→0.

The prior complete-resolvent lemma has no depth penalty; its concentration uses only np→0, and ε=(np)^1/4 works. The centered actual suffix at depth t−T keeps fixed entropy slack and gives cap-four witness M with normalized trace exp(−Ω(S)) with high probability. Terminal N† noise costs exp(O(np)) in normalized trace. The transformed resolvent witness f(X0)−I (here f denotes the resolvent function, not f_n) has cap one and no larger normalized trace. Distinguished pair fault mean channel smoothing uses K_fault≥1 with high probability, all but one Weyl background faults absorbed, mean op control from residue sampling j=T/L≫a and large θ~S. Thus exactly the same full-reference upper as fixed β>1 applies.

Below entropy the prior arbitrary-comparator lower uses canonical heavy Kraus support dimension exp[(c+o(1))n], tail expected trace exp(−Ω(S)), and deterministic output cap exp[O(S)] τ. These estimates use S→∞, a→∞, Mloc p∼cS and fixed d, not a strict fixed exponent β>1, so remain valid here.

## Limits

The assumption f_n/(ln n)²→∞ simultaneously allows the growing ghost temporal regularity and a prefix of negligible depth with T≫na. This proof does not reach f_n=Θ(ln² n), p=Θ(1/n), or β<1. Historical priority unconfirmed; internal audit requested. AI-assisted research.

