# Temporal regularity for arbitrary CPTP: exact entropy coefficient at fixed β>3/2

December 28. Companion to root-audited TEMPORAL_REGULARITY_UNITAL_EXACT_BETA_ONE. This extends temporal regularity smoothing to nonunitary Kraus histories without assuming their physical path probabilities independent of input. The exact centered first uniform-exit cancellation survives by multivariate location generating variables and indicator finite differences, with exponentially small regularity-boundary probabilities. Signed good/defect spectral clusters have refined deficit accounting exploiting history color and overlap defects. This yields centered Choi exact entropy upper for fixed β>4/3; then root-audited predictable pair-twirl physical prefix gives FULL diamond exact leading threshold for fixed β>3/2.

## Theorem

Fixed local d>=2, even n, connected graph with constant edge coverage and FULL perfect matching independent exact two-site design gates (arbitrary exact design laws). Homogeneous arbitrary local CPTP N_n, p=1−λmax normalized Choi with a=ln1/p~β ln n for fixed β>3/2 (e.g. p=n^-β). If t p a→c∈(0,∞), c≠2ln d, minimum/restart/τ complete half diamond→1 below2ln d,0 above, in probability. Exact leading t*=2ln d/S(J_N). Arbitrary nonunital incl ordinary weak AD, arbitrary dominant unitary carrier. For fixed 4/3<β<=3/2, this note proves centered Choi exact upper and full lower, not full upper (prefix comparison variance remains). For β>1 unital full separate. No claim all β>1 arbitrary CPTP.

Main centered result above entropy c>2ln d:
    E||J_Φ−Φ(τ)⊗τ||_1 <= exp(−Ω(S)),   S=n/a,
and E||J_Φ−I/q||_1→0 (output τ), q=d^(2n), for fixed β>4/3. Full prefix upgrade needs β>3/2. No physical temporal tail assumed small in diamond; paid only normalized Choi trace, then actual full CPTP suffix Uhlmann.

## 1. Regular history probability with exponential boundary control

Use canonical carrier-removed Kraus categories from prior notes: dominant K0=√(I−Qloc), Tr Qloc/d=p, ||Qloc||<=d p; normalized nojump A0=K0/√(1−p), jump A_i=K_i/√p (i>0). Each category CP normalized trace1 on τ but not TP. Full pair exact1design makes expected normalized Choi trace of fixed category location pattern exactly1, as proved. Physical Kraus path weight of location pattern S_f is p^k(1−p)^(Mloc−k), k=|S_f|. These are scalar expansion weights and expected trace probabilities, not uniform all-input actual probabilities.

For depth t (or suffix ℓ later) with t p a→c>2ln d, Mloc=nt, μ=Mloc p~c S. Choose fixed c_-∈(2ln d,c), c_+>c, usual count interval I=[ceil(c_- S),floor(c_+ S)]. Set L0=ceil(A ln n) large moment-gap constant (ensure Σ_{g>L0}κ^floor(g/b)≤n^-4), δ=(ln n)^−1/2. For any location set F, B(F) number of events with another SAME set event within 2L0 in time, arbitrary site. Define good pattern G(F) iff count in I and B(F)<=δ S (fixed threshold independent count). Let G_CP physical unnormalized CP subchannel keeping good patterns; H_CP=Φ−G_CP CP.

We need stronger than Markov for first-exit boundary. Under independent Bernoulli location set with any rate p'=p+O(p²), count μ'~c S, binomial count outside I has prob exp(−ΩS). For crowded tail B>=δ S, consider graph on occupied locations with edge if time gap<=2L0. In each nontrivial component (all vertices crowded) sorted consecutive gaps<=2L0, hence pair consecutive events to get floor(m/2)>=m/3 disjoint close pairs. Thus B>=δ S implies at least l=floor(δ S/3) disjoint occupied close pairs. Number possible unordered close pairs <=C Mloc n L0. Number l-tuples of distinct pairs unordered <=(C Mloc n L0)^l/l! (restrict disjoint only lowers). Each disjoint set of pairs all occupied probability (p')^(2l). Union yields
    Pr[B>=δ S] <=(C e Mloc n L0 (p')²/l)^l
                 <=exp[−Ω(δ S ln n)]
because Mloc p'~c S, np L0/δ=n^(1−β+o(1))polylog→0, logarithm negative (β−1+o(1))ln n. Thus tail exp(−Ω(S sqrt ln n)), stronger than exp−ΩS. This also holds uniformly for random Bernoulli on all locations EXCEPT one forced site-time j that is added: disjoint-pair matching has at most one pair containing forced j, remove it, still l−1 random disjoint pairs, same exponent. No assumption one insertion changes crowded count by a bounded amount.

Consequently E Tr H_CP(τ)=scalar Bernoulli bad pattern probability <=exp(−ΩS). This is paid only in normalized Choi trace. For each location j, if indicator G(F) changes when adding j to F⊂[Mloc]\{j}, either count condition changes at endpoint (count=k_-−1 or k_+, exp−ΩS under p'), or one of F,F+j has B>δ S (tail above even forced j). Thus uniformly j, under iid Bernoulli p' excluding j,
    Pr[1_G(F+j) !=1_G(F)] <=exp(−ΩS).             (A)
This is the boundary estimate needed for multivariate cancellation.

## 2. Multivariate centered covariance and first exits

Use exact centered identity of ARBITRARY_CPTP_POLYNOMIAL_CENTERED_BETA_TWO Section1: average relative-Kraus covariance transfer starting w=δ0−uniform label vector, final δ0 functional, equals E||J_G−G_CP(τ)⊗τ||_2². Normalized Weyl covariance diagonal before noise by full pair exact2design, local squared transfer matrices L_uv nonnegative 00,10,01,11 as previously defined; gate heatbath doubly stochastic. Let u=q^-1/2 1 and v=normalized w, Π=I−|u><u|.

Instead of two global count variables, assign variables x_j,y_j to EACH physical local site-time j (Mloc total). Local generating transfer
    L_j(x_j,y_j)=(1−p)^2 L00 + p(1−p)x_j L10 + p(1−p)y_j L01 + p² x_j y_j L11.
Product K of these local factors interspersed gate P has coefficient for pair subsets E,F exactly physical summed relative transfer, because multilinear per location. Sum coefficients over good E,F yields K_G. This is finite algebraic polynomial in 2Mloc variables; no numerical enumeration needed.

Exact first uniform exit expansion starting v:
    K v = K^perp v + Σ_j K_>j u · <u,L_j Π K_<j^perp v>,
where K^perp inserts Π after each local factor and gates preserve complement. First-exit leakage at j exactly
    <u|L_j Π = p²(x_j−1)(y_j−1)<w_j|,
    ||w_j||∞<=C_d/√q,
from trace-preserving physical effects E_x=I+(x−1)Qloc and column sum Tr(W_b† E_x W_b E_y)/d, mean over Weyls=(1+p(x−1))(1+p(y−1)), as prior. No dependence on other location variables.

After applying final δ0 row, j exit scalar is p²(x_j−1)(y_j−1) F_j(other variables). Absolute coefficient bound C_d/q times product over i≠j of positive g(x_i,y_i), as previous norm proof:
    g(x,y)=(1−p)^2(1+C p²)+p(1−p)(1+C p)(x+y)+C p²xy.
Suffix unrestricted factors positive with ℓ∞ row norms weights w00,w10,w11; projected prefix on complement ℓ1 norms same using L00=I+O(p²), L10/01=translation nonzero+O(p), L11 bounded, Π norm≤2, gates doubly stochastic, ||v||1<=2. w_j coord≤C/√q, u coord1/√q. Thus coefficient bound location-wise, no need aggregate by counts. Sum of g weights g(1,1)^(Mloc−1)=1+o(1) since Mloc p²=Θ(S p)→0; normalized product law has iid paired Bernoulli decisions per location, each marginal p'=p+O(p²), two histories may correlated within location but marginal each independent across locations.

For fixed coefficient indexed E,F excluding j, sum contributions of its four terms (x_j−1)(y_j−1) subject to good pair indicator equals that coefficient times
    [1_G(E+j)−1_G(E)] [1_G(F+j)−1_G(F)].
This is exact discrete finite difference cancellation, not count-box only. Its absolute magnitude≤1 and vanishes unless e.g. first indicator changes. By (A) under marginal independent p' law, summed absolute coefficient bound for j exits ≤(C p²/q) exp(−ΩS), uniformly j (correlation with other history irrelevant, bound one marginal). Sum Mloc exits: q-scaled total absolute ≤C Mloc p² exp(−ΩS)≤exp(−ΩS). This handles arbitrary temporal good constraint with controlled insertion boundary and all later uniform excursions (suffix unrestricted). No generic TP of good subchannel assumed.

## 3. All-complement signed defects with colored temporal regularity

Fix count k,l∈I, before conditioning good take independent uniform k-,l-subsets E,F. Overlap s, one-sided count r0=k+l−2s. Probability overlap s<=binom(k,s)(2l/Mloc)^s. As prior centered proof, expand projected L00=Id+defect O(p²), L10/01=T_nonzero+defect O(p), L11 bounded defect. Normalize each signed defect to op≤1 and factor w00=1+C p²,w10=1+C p,w11=C, algebraic probability weights p²/p for defect choices. Good translation factors nonzero Weyl marks (sampled if needed). Let d_bad count one-sided defects, g_bad ghost 00 defects, all s overlap positions defects. Good event count Gd=r0−d_bad; defect count Bd=s+d_bad+g_bad; total m=Gd+Bd=k+l−s+g_bad. W_s multiplier as prior, expectation≤1+O(S p) (overlap mean O(S p)), constants C^s absorb into combinatorial C^k+l. Tail g_bad>=k_- paid <=(C p)^k_- via binomial union since Mloc p²/k_-=Θ(p), multiply q gives exp−Ωn above entropy. On g_bad<k_- total m<=3k_+=o(n), t≫n, m/t=O(np)→0.

Restrict original E,F regular (count already I). Event set before regular condition uniform m-subset given type counts by global permutation invariance of histories and defect choices; after time regularity do NOT assume global uniform. Conditional row multisets all original category/mark/defect types, regular constraint depends only original E/F times, within-row permutation invariance persists, assignments uniform independent across rows (Cartesian product) as audited and explicitly proved in unital temporal note. Thus pure-good row T_j translation average with singleton −1/(q−1), endpoint norms<=sqrt(2/n). Mixed defect row op<=1 (fixed site order of projected factors). Absolute time-profile counts can use unconditional uniform m-set weights, restrict to profiles compatible with some regular E,F (indicator can only decrease weight), no division by good probability since G_CP unnormalized. Physical coefficient weights w_k w_l over k,l∈I total≤1.

Color ORIGINAL event positions (good or one-sided defect or common overlap) by E/F they belong to; common belongs both, can choose color for triple argument, remember both for overlap property. Ghost defects at 00 positions no original color. Total original crowded events C_crowd≤B(E)+B(F)≤2δ S. Spectral Q/E clusters as prior, classify each internal E gap long>L0 or short; long weight sum<=n^-4, short sum constant. Pure-good singleton time node type c1, pure-good ≥2 time-node cluster count c_g, defect-containing cluster count c_d≤Bd. No-good-singleton case c1=0 crucial deficit refined below.

## 4. Exact deficit inequality accounting ghost and one-sided defects

Within each spectral cluster, order its all event positions by time (ties arbitrary site order). Split at each LONG internal E time gap (positive >L0), then split runs at each ghost event (ghost as separator, remove it). Remaining runs consist solely of ORIGINAL positions with successive time gaps<=L0. For any such run of length l≥3, each sliding triple contains two same-color events within2L0, so l−2≤3 times #crowded in run, as unital proof. If run has any crowded events b>=1, total length<=2+3b<=5b; total good events in all these bad runs ≤5 C_crowd. Clean runs with no crowded event have length≤2. If a clean run contains a COMMON overlap event, it must be singleton (any other event in run shares one of its original histories with it and time gap<=L0, hence crowded). Thus clean overlap run contains zero good. If a clean run contains one-sided defect, it has at most one good event, so total such goods ≤d_bad.

Remaining clean runs contain ONLY good events, length≤2. Count them:
- In pure-good spectral clusters (c_g of them, no pure singleton because c1=0), splitting at long gaps produces at most c_g+L_pure runs; good-only clean count≤that, contributes <=2c_g+2L_pure good events.
- In defect-containing spectral cluster C with L_C long internal gaps and g_C ghosts, splitting at long gaps and each ghost yields <=1+L_C+g_C nonempty original runs. If cluster has an ORIGINAL defect (one-sided or common), at least one run contains it, so clean good-only runs ≤L_C+g_C. If cluster has no original defect, it has at least one ghost (g_C>=1), so clean good-only runs ≤1+L_C+g_C<=L_C+2g_C. In either case bound ≤L_C+2g_C. Thus those runs contribute ≤2L_def+4g_bad good events.
Summing all contributions gives deterministic
    Gd <=2 c_g + 2 L_long +4 g_bad + d_bad +5 C_crowd.
Therefore with h=floor(Gd/2),
    h−c_g <= L_long+2g_bad+d_bad/2+(5/2) C_crowd.       (B)
This is the exact compensation structure: COMMON overlap defects do not absorb clean good events at short times without crowded budget. A one-side defect can absorb one good (half lost pair cluster). Ghost may separate clean runs, cost at most two lost pair clusters. Long gaps have exponential moment weight. No claim colors independent after regularity.

## 5. Weighted cluster sums and defect probability compensation

As prior centered proof, time multiplicity compositions, row type summaries, Q/E splits and long/short labels total enumeration ≤C^m; cluster start count t^c/c!, site assignments ∏ binom(n,j)<=n^m, denominator binom(Mloc,m)>=Mloc^m/(2m!) since m=O(n/lnn), t≫n. Internal E-gap lengths summed at cost H^m constant^m, with n^-4 per long gap. For given c1,c_g,c_d, c sum, absolute term bound up to C^m:
    (m!/c!) t^(-(m−c)) (2/n)^c_g (q−1)^(-c1) n^-4L_long.
No-good-singleton c1=0 base c_g=h=floor(Gd/2), c_d=Bd (max allowed even if impossible), cmax=h+Bd. Base≤(C m/Mloc)^h (m/t)^(Gd−2h). Decrement c_g by j_g=h−c_g costs ratio ≤(C m n/t)^j_g≤[C(2+R)]^j_g with R=n²p; decrement c_d by j_d costs (m/t)^j_d≤1. By (B) and R<=n eventually,
    [C(2+R)]^j_g n^-4L_long
       <=[C(2+R)]^(2g_bad+d_bad/2+O(C_crowd)) [C(2+R)n^-4]^L_long
       <=[C(2+R)]^(2g_bad+d_bad/2+O(δ S)).
Sum possible count choices ≤C^m. Hence no-singleton absolute amplitude <=
    C^m (C m/Mloc)^h [C(2+R)]^(2g_bad+d_bad/2) exp(o(n))
because δ S ln(2+R)=O(δ n)=o(n), m/t≤1. This is conditional on type counts and regular-compatible time profiles, not actual positive amplitude sign assumption.

Average weights:
- m/Mloc=O(p) on g_bad<k_-, overlap probability ≤binom(k,s)(C p)^s, one-side defect probability ≤binom(r0,d_bad)(C p)^d_bad. Since
      s+d_bad+h >= floor((k+l)/2)+floor(d_bad/2),
  target p^floor((k+l)/2) retained, excess p^floor(d/2) pays (2+R)^(d/2): p(2+R)=O(p+n²p²)→0 for β>1. If d odd, single p^-1/2 factor ≤exp(O(lnn))=exp(o(n)), harmless. All binomial and constant factors C^m,C^s sum exp(O(k+l))=exp(o(n)).
- Ghost g probability bounded binom(Mloc,g)(C p²)^g <=(C Mloc p²)^g/g!. Multiply (2+R)^(2g), summing all g bounded exp[C Mloc p²(2+R)²]. Since Mloc p²=Θ(S p), p(2+R)²=O(p+n^4p³)=n^(4−3β+o(1))+o(1)→0 for fixed β>4/3. Thus exponent o(S) (even O(S) negligible versus n) and exp(o(n)). We do not require ghosts count small in probability after q scaling, use explicit weighted sum. Tail g>=k_- separately paid as above.
Therefore q-scaled no-singleton contribution <=q p^floor((k+l)/2) exp(o(n))=exp(−Ωn) uniformly k,l∈I, since k_− a>2n ln d. 
Exactly-one pure singleton cluster term unchanged (ignore regularity/long weights): c<=Bd+ceil(Gd/2), m−c>=h, q-scaled contribution <=C^m(m/t)^h. At least two singleton q-scaled <=C^m/q. Weight defects/overlap as prior: d+s+h>=floor((k+l)/2), p≤np→0, m/t=O(np), ghost sum≤1, gives exp−Ωn since ln1/(np)=(β−1+o(1))ln n. ≥2 q^-1 exp(-Ωn) since m=o(n). Ghost tail paid. All-complement contribution q-scaled abs exp−Ωn. Average count physical weights total≤1, regularity indicator already incorporated in restricted profiles, no conditioning non-TP maps.

## 6. Centered and noncentered actual Choi conclusions

Combine exact centered first-exit identity (Section2) and all-complement (Sections3–5):
    q E||J_G−G_CP(τ)⊗τ||_2² <=exp(−ΩS).
Cauchy-Schwarz and Jensen => expected trace error exp−ΩS. Tail H_CP positive, its normalized Choi and H_CP(τ)⊗τ both trace Tr H_CP(τ), expectation exp−ΩS by Section1. Triangle gives actual Φ centered Choi bound exp−ΩS, no diamond tail assumption.

For τ output closeness, apply positive entrywise local transfer domination from ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO to regular G_CP. Each local factor dominated by multiplier w_uv times stochastic translation (good identity/nozero mark etc, defect T_all). Interpret defect T_all as whole stochastic operator at its event location (even identity shift possible), op≤1, fixes u, so the SAME good/defect spectral cluster bound Sections3–5 applies to its complement deviation, with no sign/projection complication. Regular original positions/type counts identical. Exact uniform baseline 1/q for dominated stochastic transfer, multiplied total W_s with expectation≤1+O(S p); restricting good pair weights only decreases baseline. Therefore q E Tr J_G²<=1+o(1)+exp−Ωn =1+o(1). Also E Tr J_G=1−exp−ΩS. Thus E||J_G−I/q||_1²<=q E Tr J_G²−2E Tr J_G+1=o(1). Actual tail expected trace exp−ΩS, gives E||J_Φ−I/q||_1→0. This proves actual output approaches τ above entropy, not just centered separability.

## 7. Full prefix upgrade for β>3/2, lower all

Use root-audited PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE exactly, but now centered suffix exp−Ω(n/a) available at true entropy c>2ln d (rather than coarse β/(2(β−1))). For fixed β>3/2 choose prefix T=o(t), T≫n a, npT≫1, n² T p²→0 as proven (n³p²a→0). Align actual CPTP suffix Λ and actual restart Λ(τ) on Bell, one positive witness M<=4I trace exp−Ω(n/a), independent prefix. Predictable pair-twirl martingale compares actual prefix adjoint on fixed M to unital pair-depolarizing comparator, distinguished single pair fault among arbitrarily many unitary backgrounds smooths M by large θ∼n/a, T/L≫a. Hence full upper to suffix restart, actual restart triangle, τ comparator from output closeness. No additional condition on entropy slack. Lower below entropy for arbitrary CPTP as earlier low-rank heavy paths with expected trace concentration, deterministic output operator cap exp[O(n/a)]τ and uniform comparator spectral trim. Therefore exact full coefficient fixed β>3/2.

For 4/3<β<=3/2 this note establishes centered+noncentered Choi above true entropy and full lower, but prefix op comparison variance constraint prevents full upper; explicitly remain open. No arbitrary β<=4/3 claim (ghost factor R² bound fails). Prior and limitations: temporal regularity unital proof root-audited; new multivariate indicator leakage and refined defect accounting pending separate audit; BHH, Mele, Dalzell as earlier; no historical priority/external/Lean claim. AI-assisted research.
