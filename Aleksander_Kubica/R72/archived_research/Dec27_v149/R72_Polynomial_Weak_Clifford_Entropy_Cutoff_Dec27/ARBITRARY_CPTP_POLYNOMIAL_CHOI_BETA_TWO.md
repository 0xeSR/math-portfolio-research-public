# Arbitrary nonunital weak CPTP noise: sharp polynomial Choi entropy threshold p=o(n^-2)

December 27. This removes Pauli/unital restriction from the normalized Choi entropy threshold, with a separate complete-diamond upgrade in companion note. Native periodic 1D even alternating independent full pair Haar/exact two-design gates. Homogeneous arbitrary qubit CPTP noise N_n at every site/layer, p=1−λmax normalized Choi, a=ln1/p=o(n), n²p→0. If t p a→c≠ln4 positive finite, normalized Choi J_Φ trace distance to I/q tends1 below ln4,0 above (in probability). More strongly below ln4 min over arbitrary replacer COMPLETE half diamond tends1. Above threshold normalized Choi only in THIS note, no direct full diamond claim. Nonunital including extremal ordinary weak AD. We use positive entrywise domination of relative-Kraus covariance by marked Pauli translations, compensating all exceptional defects with their small probabilities. Additive Choi error polynomial O(sqrt(kp)), not exponential as Pauli case.

## 1. Canonical Kraus normalization and carrier

As in ALL_QUBIT_CPTP_ULTRAWEAK_PROFILE earlier, orthogonal canonical Kraus K0,K_i (i>0) with normalized HS inner product Tr A†B/2, dominant norm²1−p, others total norm²p. Polar K0=V sqrt(I−Q), Q>=0, Tr Q/2=p, ||Q||<=2p. Remove carrier output Ad_V into subsequent full pair gates preserving exact-design independence, final carrier harmless (I/q invariant under output unitary). Denote carrier-removed Kraus again K0=sqrt(I−Q), K_i. Orthogonality gives Σ_i>0 |Tr K_i/2|²=O(p³) as prior note. Thus normalized category operators
    A_0=K0/sqrt(1−p)=a_0 I+B0, Tr B0=0, ||B0||op=O(p), a_0 real positive, a_0²=1−||B0||_2²=1+O(p²);
    A_i=K_i/sqrt(p) for i>0, Σ ||A_i||_2²=1, Σ |Tr A_i/2|²=O(p²).
Here ||·||_2 normalized HS. Constants absolute for small p. Category0 single normalized no-jump Kraus, category1 family normalized jumps, each CP map has normalized trace on τ equal1 but need not TP.

For M=nt locations and subset S count k, let CP path map use normalized category1 on S, category0 elsewhere with realized gates. Define Λ_k average over uniform k-subsets S. Its normalized Choi J_k PSD not necessarily density. Actual channel Φ=Σ_k w_k Λ_k, w_k=binom(M,k)p^k(1−p)^(M−k), exact CP decomposition. Since full-pair exact1design layer averages ANY system operator to normalized trace scalar I, expected Choi trace of every normalized pattern =1 by induction (evaluate path trace from τ, each local normalized category on τ has trace1). Thus E Tr J_k=1, although trace not1 pointwise.

## 2. Exact relative-Kraus covariance and entrywise positive local domination

For two normalized paths S,T and their Kraus labels, cumulative Kraus products U_S,U_T (nonunitary). Relative operator X=U_S U_T† evolves by ideal gate conjugations, and at each site noise multiplies left by current category Kraus A_i and right by A_j†. Sum squared Choi overlaps =Σ_{Kraus pairs}|Tr X/D|². As in HAAR_POLYNOMIAL_WEAK_BETA_THREE Section1, full independent pair exact2design twirl of covariance |X><X| diagonalizes in Pauli basis with same pair heatbath Markov, valid ANY operator X, no unitary assumption needed. After each gate twirl, local noise transfer on diagonal squared coefficient vector is tensor product over sites of nonnegative 4×4 matrices
    (L_uv)_{a,b}=Σ_{i in category u,j in category v}|<P_a,A_i P_b A_j†>|²,
where u,v in {0,1}, P Pauli labels including identity. Noise may create off-diagonal covariance, but next independent full layer kills it and diagonal sector traces depend only on incoming diagonal. Final identity coefficient gives averaged squared overlap. All sums over Kraus families incorporated exactly by linearity and tensor factorization. Starting X=I label delta0. Thus E Tr J_k² is average over S,T uniform k-subsets of resulting nonnegative-transfer return to zero.

Let T_all be uniform translation on local label group F_2², matrix all entries 1/4, and T_rho any convolution by a probability law on nonzero Pauli marks. We claim entrywise positive inequalities
    L_00 <= w0 [(1−r0) I + r0 T_all],      w0=1+O(p²), r0=O(p²);
    L_10,L_01 <= w1 [(1−r1) T_rho + r1 T_all],     w1=1+O(p), r1=O(p);
    L_11 <= w2 T_all,     w2 absolute constant>=1.
Coefficients can choose deterministic values w0=1+C p², r0=C' p²/w0 and w1=1+C p, r1=C' p/w1 with sufficiently large absolute constants; only order bounds matter. T_rho possibly different for 10 and 01 but homogeneous across locations. Proof:
* 00: A0 P_b A0 =a0² P_b+a0(B0 P_b+P_b B0)+B0 P_b B0. Diagonal coefficient linear term zero because <P_b,B0 P_b>=Tr B0/2=0 and same on right. Diagonal squared coefficient<=1+O(p²); all offdiagonal amplitudes O(p), squares O(p²). Thus domination by (1+C p²)I+C p² T_all. Renormalize multiplier.
* 10: leading A_i P_b times scalar a0, squared coefficient sum is convolution by squared Pauli expansion weights of A_i (unitary Pauli multiplication permutes labels), normalized total1 and identity mark weight O(p²). Error A_i P_b B0 squared coefficient sum<=Σ||A_i P_b B0||_2²<=||B0||op² Σ||A_i||_2²=O(p²). By |x+y|²<=(1+p)|x|²+(1+1/p)|y|², total entrywise <=(1+C p) T_nonzero + C p T_all, moving tiny identity mark mass into constant T_all (I entrywise<=4 T_all). Same proof 01 with adjoint family. Renormalize.
* 11: every entry nonnegative bounded by total Σ_i,j||A_i P_b A_j†||_2² <= 2 Σ_i||A_i||_2² Σ_j||A_j||_2²=2, since ||A_j||op²<=2||A_j||_2². Thus <=8 T_all. No TP assumption.

All subsequent Markov/gate matrices nonnegative, so their product entrywise dominated by replacing these local factors. For fixed S,T overlap s, r=k−s, total multiplicative weight
    W_s=w0^(M−2k+s) w1^(2r) w2^s
times collision probability of an ordinary random Pauli marked difference history: at 00 positions independent ghost translation T_all with prob r0 else identity; at 10/01 independent nonzero mark except defect T_all prob r1; at 11 uniform mark T_all. This is a probabilistic domination model for averaged covariance only, not physical Kraus probabilities.

## 3. Defect counting preserves entropy exponent

Work typical k∈[c_- n/a,c_+ n/a] with ln4<c_-<c<c_+, t p a→c. Thus k=o(n), k/M=Θ(p), k/t=Θ(np), k n/t=O(n²p)→0, M p²=Θ(kp)→0. Overlap s has probability <=binom(k,s)(2k/M)^s, exactly as prior. Also E w2^s≤1+Σ_{s>=1}binom(k,s)(2w2 k/M)^s≤1+O(k²/M)=1+O(kp), since k²/M=Θ(kp)→0. Deterministic remaining factors <=exp[O(M p²+k p)]=1+O(kp). Therefore E_{S,T} W_s <=1+O(kp). This is small but NOT exponentially small excess.

Let d_bad be number of erased one-sided nonzero difference marks (at most 2r, erasure possible only defect, probability<=C p per event independent given S,T). Let g count all 00 ghost choices (including zero mark). Number of actual nonzero effective translations m then satisfies
    m>=2r−d_bad,   m<=2r+s+g<=2k+g.
Conditional g>=k, its probability <=binom(M,k)(C p²)^k <=(C' M p²/k)^k=(C'' p)^k; uniform S,T. Weight W_s unaffected ghost choice, E W_s bounded. Since k a>n ln4 by fixed linear slack, q-scaled contribution of g>=k to purity tends exp(−Ωn) even trivial collision<=1.

On g<k have m<=3k and floor(m/2)=h>=max(0,r−ceil(d_bad/2)), so **d_bad+h>=r**. Given r,s,d_bad,g,m (and any further mark-type summaries), model invariant under permutations of all M positions because original uniform subsets and homogeneous independent local mark rules, including domination ghosts. Thus actual nonzero translation set uniform m-subset. Conditional per-time multiplicities and nonzero mark multisets, distinct-site assignment uniform and factorizes across times as earlier ALL_PAULI_AND_UNITAL_POLYNOMIAL_WEAK. Therefore spectral Q/E cluster estimate applies uniformly for these marked histories:
    P_collision <= 1/q + C^(m)/q² + C^m (C m/t)^h/q + C^m (C m/M)^h .
For m>=2 this is exactly proof there, odd counts allowed, condition (3k) n/t→0 ensures geometric dominance. For m=0,1 interpret h=0 and inequality trivial≥1; no issue. Constants can enlarge to C^{3k} and replace m by 3k in bases (when h=0 base^0=1).

Average terms:
- baseline 1/q weighted ≤[1+O(kp)]/q.
- ≥2 singleton deviation C^{3k}/q² weighted ≤[1+O(kp)]C^{3k}/q².
- No-singleton term: bound d_bad event probability <=binom(2r,d_bad)(C p)^d_bad by union (s=0 etc valid). Since k/M=Θ(p) and h+d_bad>=r, product of this with (Ck/M)^h ≤C^{O(k)} p^r times binomial factor. Sum d_bad ≤2^{2k}; overlap s costs ≤binom(k,s)(C p)^s, W_s≤exp(O(kp))w2^s absorbed C^k. Sum s≤2^k yields whole ≤(C_3 p)^k.
- Exactly-one singleton q^-1 term: k/t=Θ(np), base np→0. Since p≤np, both defect and overlap probabilities also bounded by same powers of np, so d_bad+h+s>=k again; total ≤(C_4 np)^k/q.
No need count g<k probabilities individually; conditional estimates uniform g,m and their weights sum≤1. Same for mark summaries. This also covers r=0 entirely by overlap exponent s=k. Thus
    q E Tr J_k²−1 <= O(kp) + (1+O(kp)) C^{3k}/q + (C_4 np)^k + q(C_5 p)^k.      (1)
All but O(kp) terms exp(−Ωn): k=o(n), a−ln n≥a/2 under n²p→0, k a>n ln4. This estimate is not just collision baseline with untracked multiplicative constant. Since E Tr J_k=1, (1) gives
    E ||J_k−I/q||_1² <= q E Tr J_k²−2 E Tr J_k+1 = q E Tr J_k²−1 = o(1).
J_k PSD possibly subnormalized/supernormalized, inequality Cauchy still valid. Atypical k contribution to full actual Choi trace difference expected≤Σ_atyp w_k(E Tr J_k+1)=2Pr[atyp]→0 by ordinary binomial w_k. Convexity proves E||J_Φ−I/q||_1→0 above threshold. No pointwise Kraus count conditioning TP assumed.

## 4. Lower arbitrary comparator with subexponential output operator bound

If t p a→c<ln4 choose k_h=c_+ n/a with c<c_+<ln4. Actual positive Choi contribution of Kraus patterns ≤k_h has expected trace Pr[K<=k_h]→1 by normalized path expected traces. Full Choi trace1; discarded positive trace expectation→0 implies discarded trace o(1) in probability. Heavy paths span size r_h<=Σ_{j<=k_h}3^j binom(M,j)≤(k_h+1)3^k_h(e M/k_h)^k_h, so r_h/q≤exp(−Ωn) uniformly gates. Let Q_h projection onto this realization-dependent span; actual Choi acceptance≥heavy trace w.h.p.

Nonunital output marginal need not exactly τ here. Deterministically carrier-removed N differs Id O(p) diamond by canonical polar Kraus bound, hence N(I)<= (1+C p)I (also direct Q effects: K0²=I−Q, Σ K_i K_i†<=2p I). Carrier conjugation doesn't affect bound. Applying n local channels and arbitrary unitary layers preserves upper operator order, so actual output Φ(τ)<= (1+C p)^(nt) τ=exp[O(n/a)] τ, subexponential factor. For any comparator ω, choose spectral P onto eigenvalues<=g/D with g=exp(εn) for small fixed ε below heavy rank-deficit exponent. Complement rank<=D/g, actual marginal tail≤exp[O(n/a)]/g→0 uniformly. Effect (P⊗I)Q_h(P⊗I) true acceptance≥heavy mass−2sqrt(tail), comparator acceptance≤g r_h/q→0. Thus min over all replacers half diamond→1 in probability, also Choi half trace to I/q→1 (heavy support alone). Actual restart ≥minimum lower. Upper complete pending companion prefix proof.

## 5. Scope and prior

New method nonunitary relative-path positive entrywise transfer domination, using dominant canonical Kraus near-identity and entropy compensation for stochastic domination defects. BHH gap, Haar covariance and prior spectral-cluster proof credited; Mele fixed/weak complete forgetting prior and Dalzell measured white-noise as earlier. No historical priority; normalized Choi upper only here. Arbitrary nonunital qubit maps incl ordinary diminishing AD, p=o(n^-2), native full-pair random exact designs. No β<=2 or direct full diamond inference. AI-assisted research.
