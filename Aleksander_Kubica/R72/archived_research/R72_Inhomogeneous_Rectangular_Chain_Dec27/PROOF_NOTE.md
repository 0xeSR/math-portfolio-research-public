# Full inhomogeneous rectangular Haar-Stinespring chain profile under strict internal cut slack
Private R72 extension, 27 Dec 2026. Uses prior audited sequential Gaussian Wick/isolated-block proof for square equal-dimension chains, extends to unequal logical/environment dimensions with strict per-link dimensional slack. Includes time-dependent nonunital reset noise preserving varying logical subsystem dimensions. Not local elementary gate depth; historical priority unconfirmed.

## Statement
Fix q≥1. For size parameter n→∞, let K_0,...,K_q and M_1,...,M_q integer dimensions with

   ln K_j = n a_j + o(n),   a_j>0;
   ln M_j = n b_j + o(n),   b_j>0.

Assume strict **internal cut slack**, here imposed by simple sufficient local inequalities

   b_j > |a_j−a_(j−1)|,    j=1,...,q.

Take independent Haar-Stinespring channels L_j:C^{K_(j−1)}→C^{K_j} with environment dimension M_j (Haar isometry into K_j M_j dimensions, then trace environment), and L=L_q...L_1. Define λ_n=(∏_j M_j)/(K_0 K_q). Then:

* if λ_n→0, min-replacer half diamond→1;
* if λ_n→λ∈(0,∞), both tracial-output-replacer and min-replacer half diamond converge to (1/2)∫|x−1| dMP_{1/λ}(x), the mean-one MP law of aspect c=1/λ;
* if λ_n→∞, both errors→0.

Convergence in probability. In the positive finite case λ_n critical on exponent scale, so Σ b_j=a_0+a_q. If λ_n→∞ on strict exponent scale Σ b_j>a_0+a_q, or equal exponents and subexponential divergent ratio, both covered. For vanishing ratio arbitrary strict/equal exponents as above. No claim of profile when internal cuts themselves tie or local dimension slack fails.

Special physical family: local physical d fixed, first noise resets auxiliary and preserves k_0 subsystem, thereafter noise at layer j preserves k_j and resets m_j=d/k_j to pure; all integers k_j,m_j≥2. Independent full global Haar gates before each subsequent reset restrict to rectangular Haar isometry K_(j−1)=k_(j−1)^n → K_j M_j=d^n. If k_j nonincreasing, local internal slack holds since a_(j−1)<ln d=a_j+b_j and a_j≤a_(j−1)<a_(j−1)+b_j. Thus exact threshold Σ_{j=1}^q ln m_j vs ln k_0+ln k_q, critical equality min-replacer/full diamond c_*=3√3/(4π). Genuine non-EB nonunital time-varying physical family, no local depth claim. More general nonmonotone dimensions satisfying local inequalities also covered.

## 1. Rectangular Gaussian replacement and tracial baseline bound
For j fix A=K_(j−1), B=K_j, M=M_j. Take independent B×A complex Gaussian G_i with entries variance 1/(BM), T_j(X)=Σ_i G_i X G_i†, S_j=Σ_i G_i†G_i. Normalized L_j=T_j∘Ad_{S_j^-1/2} Haar-Stiefel by left invariance. Input Gram mean I_A; vertical stack dimensions BM×A. For fixed unit vector, quadratic form is mean of BM independent exponentials; 1/4-net over sphere A (≤9^{2A}) and Chernoff give ||S_j−I||∞≤C√(A/(BM)) with failure e^-cA, since A/(BM)→0 exponentially by a_prev<a_j+b_j. Thus L_j−T_j diamond→0 exactly as previous critical proof: CP map norm ||T_j||diamond=||S_j||∞, normalization multiplier error O(√(A/(BM))) in diamond. Fixed-q composition telescope yields ||L−T_q...T_1||diamond→0 in probability. No rescaled Choi operator closeness assumed.

Output Gaussian Gram T_j(I_A) has mean (A/B)I_B; horizontal stack dimensions B×AM. Normalized relative Gram (B/A)T_j(I_A) has concentration ||...−I||∞≤C√(B/(AM)), failure e^-c B, by same net on sphere B, since a_j<a_prev+b_j. S^-1≤(1+o)I_A then implies L_j(I_A/A)≤(1+o)I_B/B in PSD order. Positivity and iteration give actual composed output baseline σ=L(I/K0)≤(1+o)I/Kq, w.h.p. This operator upper is used for lower when λ→0.

Let Z=(T_q...T_1⊗id)(|Ω_{K0}><Ω_{K0}|) on output Kq and reference K0, PSD, W=(K0 Kq)Z. Z not necessarily trace1, but close in trace to actual normalized Choi via diamond approximation.

## 2. Weighted exact Wick path formula
For l replicas and permutation operators P_π, length |π|=l−cycles, d(π,σ)=|π^-1σ|, Gaussian moment pairing for rectangular map j gives its adjoint replica action on output permutation P_σ:

   E (T_j†)^⊗l(P_σ) = Σ_{π∈S_l} M_j^(−|π|) K_j^(−d(π,σ)) P_π^{input}.

Proof same index pairing as previous square note: Kraus constraints yield M_j^{cycles(π)}, variance (K_j M_j)^−l, contracting output permutation against matched P_π yields K_j^{cycles(π^-1σ)}. Remaining input permutation on K_(j−1). No extra K_prev factor until next contraction. Moving backward from output boundary γ_B at j=q+1, then Bell contraction at K0 with reference boundary γ_R, obtains exact

 E Tr[ Z^⊗l (P_{γ_B}⊗P_{γ_R}) ]
    =Σ_{π_1,...,π_q} ∏_{j=1}^q M_j^(−|π_j|) ∏_{j=0}^q K_j^(−d(π_j,π_{j+1})),

where π_0=γ_R, π_(q+1)=γ_B. Each internal edge uses the actual logical dimension at that interface; exact variance normalization accounted. To normalize mixed-boundary moments multiply by K0^{|γ_R|} Kq^{|γ_B|}, so diagram weight exp[−n E+o(n)] for fixed l,q, with

  E=Σ b_j |π_j| +Σ_{j=0}^q a_j d(π_j,π_{j+1}) − a_0|γ_R| −a_q|γ_B|.

We analyze when Σ b_j≥a0+aq; vanishing λ lower separate.

## 3. Scalar coarea cut energy determines dominant diagrams
Put x_j=|π_j| including endpoints x0=|γ_R|, x_(q+1)=|γ_B|. Decompose

  E = E_len + Σ_{j=0}^q a_j [d(π_j,π_(j+1))−|x_j−x_(j+1)|],
  E_len = Σ b_j x_j +Σ a_j |x_j−x_(j+1)| −a0 x0−aq x_(q+1).

Metric extra nonnegative by triangle inequality. Threshold each x at level u≥0, let S⊂[q] occupied internal vertices with x_j>u, L,R∈{0,1} endpoint occupancy. Coarea exactly expresses E_len as integral of cut defect

  cost(S;L,R)−(a0 L+aq R),
  cost=Σ_{j∈S} b_j +Σ edges a_j 1_{occupancies differ}.

For empty S defect0. For nonempty S decompose into disjoint contiguous intervals. Strictly interior interval adds its positive b sum and two edge costs. Prefix [1,r], r<q, contributes Σ_{1..r} b_j + a_r + a0(1−2L), at least Σ b+a_r−a0>0 by local b_j>|a_j−a_prev| telescoped. Suffix [l,q], l>1, at least Σ_{l..q} b_j+a_(l−1)−aq>0 similarly. These interval contributions add because gaps separate edges. Full interval [1,q] contributes Σ b_j+a0(1−2L)+aq(1−2R), minimum Σ b_j−a0−aq. In strict total case all nonempty S defects positive. In equal total case only full S with L=R=1 has zero defect, all other nonempty S positive. This proves E_len≥0 and allows choose δ>0 minimum of finitely many positive cut gaps (depending fixed a,b,q). Internal cut slack thus rules out other bottlenecks.

Strict total: E=0 iff all internal x_j=0, so all π_j=id. Equal total: E_len=0 iff all internal x_j equal m_0≤min(x0,x_(q+1)) (otherwise positive-measure levels where S proper nonempty or endpoint absent with S nonempty); E=0 additionally all metric extras zero, so internal distances zero (lengths equal), constant π geodesic id to each boundary (endpoint d equals length difference). Conversely these give E=0.

Under critical Σ b=a0+aq, weight for constant geodesic π is exactly λ_n^(−|π|), using actual dimensions in formula: boundary distances |γ_R|−|π|, |γ_B|−|π|, internal distances0. If λ_n→λ>0 finite, dominant weights →λ^(−|π|). If λ_n→∞, only identity path survives. All E>0 weights vanish exponentially despite exp(o(n)) factors (fixed replicas/permutations). In strict total λ∞, identity alone. Thus ordinary normalized trace moments of W limit MP_{1/λ} moments if λ finite, δ1 moments if λ∞. Variance uses two disjoint cycles and geodesics factor across them as prior square proof, giving moments in probability and weak ESD convergence plus second-moment uniform integrability.

## 4. Weighted centered partial trace concentration
For fixed p≥1, normalized partial trace T_p=(1/Kq)Tr_B W^p on reference K0. Norm target scalar limiting ordinary p-moment. For r ordered p-blocks, normalized Tr(T_p^r)/K0 uses boundary γ_B=r disjoint p-cycles and γ_R concatenated full pr-cycle, prefactor K0^{pr−1} Kq^{pr−r}, exactly boundary normalization above. Opposite partial trace swaps roles/dimensions. Input/output unitary invariance Gaussian composition gives ET_p scalar μ_p(K)I. Ordinary p-moment determines scalar limit.

Exact isolated-block cancellation from prior square proof still holds: expanding centered trace moment against μ_pI, term with absent blocks can split full diagrams only when each absent block preserved by every π_j. All M length and K internal distance exponents additive on preserved disjoint components. For the concatenated boundary (R here), removing one isolated block changes final/initial distance by +1 (joining two cycles on distinct sets via transposition), but also corresponding boundary |γ_R| by +1; both use *same physical edge dimension K0*, cancel exactly. Other boundary separate p-cycles additive. Iteration gives exact diagram-weight multiplicativity despite unequal dimensions. Coefficient Σ_{B⊂I_iso}(−1)^|B| cancels all isolated-block diagrams; remaining every original block mixed somewhere. Swapped partial trace same with Kq joining edge. No approximate cancellation or identical environment assumption.

Need weighted deficit bound to control centered moments. Let V=max internal x−min internal x, and D_int=Σ_{j=1}^{q−1} d(π_j,π_(j+1)). Coarea shows E_len≥δ V: levels between internal min,max have proper nonempty S, hence gap≥δ under any endpoint status. Also for either endpoint x_e with adjacent internal x_i, E_len≥δ (x_i−x_e)_+: levels between endpoint and larger adjacent length have S nonempty with that endpoint absent, hence gap≥δ even if S full. Let a_* = min_j a_j>0. Then

   D_int ≤ Σ internal |x_j−x_next| +Σ metric extras
          ≤ (q−1)V +E/a_* ≤ [(q−1)/δ+1/a_*]E = C_1 E.

Let π_* minimize internal length m_0; γ_blk is boundary with r separate blocks (either end), adjacent permutation π_i. Define e_blk=|π_*|+d(π_*,γ_blk)−|γ_blk|. By path triangle, d(π_*,γ_blk)≤d(π_i,γ_blk)+D_int. Write endpoint distance as |x_i−x_e|+extra; using m_0≤x_i, we get

   e_blk ≤ 2(x_i−x_e)_+ +extra+D_int
          ≤ (2/δ+1/a_*+C_1)E = C_2 E.

As proved in previous critical note's block-connectivity lemma, e_blk(π_*)≥number original blocks mixed by π_*: shortest path id→π_* only merges, each cross-block connectivity component needs splits to restore γ_blk, excess length twice splits. Traverse internal path from π_* in both directions, at most2 D_int new mixed blocks (each transposition touches at most2 previously isolated blocks). With all r mixed in noncancelled diagram,

   r≤e_blk+2 D_int≤(C_2+2C_1) E=:C_3 E.

Thus E≥r/C_3. For fixed even r choose r/C_3>max(a0,aq), possible since constants fixed and independent p,r (cut gaps depend q,a,b only). Number diagrams≤((pr)!)^q fixed. Each noncancelled actual weight exp[−n E+o(n)], with o(n) uniform over finite diagrams. Therefore unnormalized centered trace moment on either leg ≤exp[n a_side−n r/C_3+o(n)] times fixed count→0. Positivity of even Hermitian powers and Markov give ||T_p−μ_p I||∞→0. This proves scalar operator convergence for partial traces of all fixed polynomial powers. No q or moment-degree growth needed.

As in prior critical proof, continuous |x−1| and near-step indicator 1_{x>1} follow by polynomial approximation on fixed [0,L] beyond compact limiting support; high-power tail dominated by moment m_P≤support_max^P, use operator-valued partial trace positivity. For λ∞, limit δ1, only |x−1| needed (indicator discontinuous at1 not used in that regime). For finite λ, MP_c no atom at1, step sandwich works.

## 5. Operational diamond profile and uniform comparator lower
Unnormalized Choi of Gaussian T−R_{τ_Kq} is K0(Z−I/(K0 Kq))=(W−I)/Kq. HP CP split bound gives diamond≤||(1/Kq)Tr_B|W−I|||∞; Bell lower is normalized Choi trace distance. For finite λ and λ∞, partial-trace and ESD limits make both converge to ∫|x−1| dμ (μ=MP_c or δ1). Actual Haar transfers by diamond approximation. At finite λ, effect E=1_{W>1} has normalized opposite partial trace (1/K0)Tr_R E→μ((1,∞))I_Kq; every comparator ω⊗I/K0 acceptance same up to o uniformly ω. Actual Bell output acceptance→∫_{x>1} x dμ, transferring from Gaussian Choi trace closeness. Difference→half absolute integral, proving min-replacer lower matches tracial upper. At λ∞ error→0 already.

If λ_n→0, actual normalized Choi J rank≤R=∏ M_j=o(K0Kq). Baseline σ≤(1+o)I/Kq via section1. Choose Q on J eig≥η=1/√(R K0Kq), actual acceptance≥1−Rη. PSD J≥ηQ yields σ≥η Tr_R Q. Any comparator ω⊗I/K0 acceptance≤||Tr_R Q||∞/K0≤(1+o)/(η K0Kq)=(1+o)√(R/(K0Kq))→0. Thus min-replacer→1. Full proof does not require λ exponent strictly negative.

## Scope/prior hold
Random tensor-network cut/geodesic techniques strongly prior, e.g. arXiv:2206.10482 and follow-on literature; internal-cut slack is a chain-network cut condition. Standard Gaussian moment/partial trace diamond precedents credited in sibling square critical proof (Nechita et al. 1612.00401; Vattathode Prem et al. 2612.22373). Candidate distinct deduction is rectangular weighted chain exact profile plus uniform min comparator via isolated-block centered moment cancellation under strict internal cut slack. Historical priority not established. No conclusion when other internal cuts tie/beat, or for arbitrary physical nonunital local gates/elementary depth. No Lean verification. AI-assisted research and writing.
