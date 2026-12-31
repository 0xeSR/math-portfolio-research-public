# K147: exactly two macroscopic faces and deterministic interior contour for noncritical regular tails

**New complete written theorem for the indicated noncritical family, submitted for independent review (subsequent independent internal review passed at the precise stated scope).** For genuinely noncritical finite-radius KMSW weights whose boundary-tilted per-split probabilities are regularly varying q_r~kappa r^(-alpha-2)L(r), alpha>1, L slowly varying positive, the weighted fixed-boundary finite maps have a two-giant condensation shape. This addresses the drift-failure regime of the original K147 question in a standard broad class, including every regularly varying noncritical law a_k with finite center sum at the radius. It does not claim arbitrary irregular no-attraction laws, no full ordinary metric convergence.

## 1. Theorem

Fix the weighted KMSW path length N from (0,b) to (c,0) in the nonnegative quadrant, fixed b,c≥0 integers. At boundary tilt lambda=R with B(R)<1, the iid step law e=(1,-1) probability p>0 and (-i,j) probability q_(i+j) is integrable, with
    delta = p - (1/2) sum_r r(r+1)q_r >0,
    E(X,Y)=(delta,-delta).
Assume q_r~kappa r^(-alpha-2)L(r), alpha>1, kappa>0, L slowly varying positive. In particular every sufficiently large width positive, gcd g=1. Condition iid steps on the quadrant and fixed endpoint (same law as original weighted maps). Then as N→∞:
- With probability tending to1 there are two distinct faces with normalized widths converging in probability to delta and delta, and the largest remaining width divided by N converges to zero.
- Their chronological times divided by N converge to 0 and 1 respectively. First face has horizontal decrement o_P(N) and vertical increment delta N+o_P(N); last face has horizontal decrement delta N+o_P(N) and vertical increment o_P(N).
- For each fixed 0<epsilon<1/2, uniformly in epsilon≤t≤1-epsilon,
      S_floor(Nt)/N → (delta t, delta(1-t)) in probability.
  The natural macroscopic jumps at times tending0 and1 preclude full-path J1 convergence to a path starting and finishing continuously at0; the asserted deterministic limit is on compact interior subintervals. This is the exact prescribed original fixed-boundary law, not an extra conditioning on large faces.
- The finite-size killed weight is at least C q_floor(delta N)^2, with C>0, hence all sufficiently large sizes admissible. This lower bound is used in the argument, not asserted sharp partition equivalent.

The proof has a finite combinatorial coefficient mechanism ensuring three or more macro faces have negligible mass, then truncated heavy-tail concentration for the remainder. The exact initial BFR constant-term identity credited to Bousquet-Melou–Fusy–Raschel arXiv:1905.04256 Cor.3.3, simplified in companion K147_sharp_stable_fixed_boundary_partition.md §1 (which is a polynomial identity for arbitrary nonnegative p,q, not relying on criticality).

## 2. Polynomial lower bound by explicit valid completions

Take N-2 ordinary iid middle steps. Write sums X_tot,Y_tot. By law of large numbers X_tot/N→delta, Y_tot/N→-delta. Prepend a pure-vertical face (0,j) where j=-b-Y_tot, and append a pure-horizontal face (-i,0), i=X_tot-c. On typical middle words i,j>0 and i/N,j/N→delta. This produces correct endpoint. The middle path stays nonnegative iff all X partial sums are nonnegative and all reversed partial sums of -Y are nonnegative, since its initial vertical height=-Y_tot and terminal vertical height zero. These simultaneous events have probability bounded below by a positive constant: choose H fixed and require first and last H middle steps e, probability p^(2H)>0. On remaining iid steps, respective forward X and reverse -Y have positive drift; their running infima are finite a.s. by strong law, so choose H large enough that probability either infimum<-H is less than1/2 (union bound, no independence between these requirements needed). Forced e steps in both directions only improve the two buffers; LLN for middle sums still holds under this forced-edge event, their probability of significant deviation tends zero. Thus event including typical i,j ranges has probability≥c>0 for all large N. Each middle word gives unique full word, with weight its own probability times q_i q_j; by uniform convergence theorem for fixed-factor regular variation, inf over i,j in [0.9 delta N,1.1 delta N] of q_i q_j is comparable to q_floor(delta N)^2. Summing gives
    P_N^+ >= c q_floor(delta N)^2 ~ c' N^(-2alpha-4) L(N)^2.   (LB)
Here constants may depend on fixed law and boundaries; no parity problem since q eventually positive.

## 3. Exact filtering by face-width multiset, including p factors

Let S(A,B)=p/(AB)+sum_r q_r sum_(i=0)^r A^i B^(r-i), probability generating function of transformed step (-X,Y); symmetric in A,B. For n=N+2, k_j=c+b-j+2 and l_j=j+1, companion exact identity (∗) says
    p²(N+1)(N+2) P_N^+
      = sum_(j=0)^b l_j k_j CT [A^k_j B^(l_j+1)-A^(k_j+1)B^l_j] S^n.       (CT)
Crucially this holds as a polynomial identity in p and q_r for fixed N,b,c: derive for finite width via formal BFR with arbitrary weights; fixed length total width bounds make truncation exact. Every monomial on the LHS has p factor raised by precisely two from original word, and the identical face multiset. Therefore one can restrict both sides to ANY event E depending only on degree multiset (e.g. number of widths ≥eta N). The right side then sums iid free n-step words constrained by E for their face multiset. The extra two steps are automatically accounted for by p² and total exponent identity, so face multiset events refer to original N as well.

Given full free n-step sequence of labels "SE" or widths, let E_0 count SE, and W=sum face widths. Conditional on labels, splits are independent uniforms U_r on {0,...,r}. Let I=sum horizontal sizes i of faces, pmf F. Then transformed total (-X,Y)=(I-E_0,W-I-E_0). For the bracket above to be nonzero require
    W-2E_0 = -(b+c+4),                                           (T)
and it equals
    F(E_0-k_j) - F(E_0-k_j-1).
Both arguments lie at fixed (possibly half-integer) offsets from W/2 depending on b,c,j. F is symmetric about W/2 by split symmetry. The following bound is valid without knowing exact unimodality:
    |F(E_0-k_j)-F(E_0-k_j-1)| <= C_(b,c) sup_i |Delta² F(i)|.
Indeed write D_i=F(i)-F(i-1). Symmetry gives D_i= -D_(W+1-i). Its negative counterpart is within O_(b,c)(1) integer indices; 2|D_i| bounded by sum of intervening |D_(i+1)-D_i|. If indices coincide D_i=0. This works for either parity W.

If at least three face widths r,s,t≥eta N, use two uniform factors for two finite differences of the convolution F: Delta U_r=(pointmass_0-pointmass_(r+1))/(r+1), similarly for s. Remaining independent distribution contains U_t, so its sup mass ≤1/(t+1) by convolution. Thus
    sup |Delta² F| <= 4/[(r+1)(s+1)(t+1)] <= C_eta N^-3.        (S)
This is exact, not a Gaussian or smoothness approximation. It is the crucial gain beyond counting free large-jump probabilities.

## 4. Excluding three or more macroscopic faces

Define scalar label signed width Z=-2 for SE and Z=r for a face of width r. Then EZ=-2delta and tail of its positive part of regular variation -alpha. For Z≥0, P(Z=r)=(r+1)q_r~kappa r^(-alpha-1)L(r). For any fixed eta>0, union over triples of distinct free step indices all with widths≥eta N satisfying (T). Condition on the widths at first two and on all labels except the third. Total (T) makes the third's width uniquely specified. If within allowed region [eta N, 2n] (total positive width ≤2n by (T)), its probability ≤C_eta N^(-alpha-1)L(N); otherwise zero. Each of first two independent tail probabilities ≤C_eta N^-alpha L(N). Union over ≤n³ triples gives
    P_free(T and ≥3 widths≥eta N) <= C_eta N^(2-3alpha) L(N)^3.
Use exact event-filtered (CT), sum finite j weights and bound brackets by (S):
    P_N^+(≥3 widths≥eta N)
      <= C_eta N^-2 N^-3 N^(2-3alpha)L(N)^3
      = C_eta N^(-3alpha-3)L(N)^3.
Divide by (LB): conditional probability ≤C_eta N^(1-alpha)L(N)→0 since alpha>1. This estimate uses no unknown geometry of multiple giant placements. A naive unconstrained big-jump count without the second-difference gain would fail.

## 5. Truncated heavy-tail concentration lemma

For any iid real variable H with finite r-th absolute moment for some 1<r<min(alpha,2), truncate at labels of width≤eta N (zero contribution from a larger width) or directly at |H|≤eta N. In applications bounded deterministic unit SE contributes regardless. Let H_N denote truncated H; |H_N|≤C eta N for N large (absorb fixed constants), mean tends EH by integrability. Uniform E|H_N-EH_N|^r bounded. For every s>0, choose theta=(r-1) log N/(C' eta N) with C' large fixed. For centered V=H_N-EH_N, using |e^u−1−u|≤C_r |u|^r e^|u| (valid for 1<r<2 by split |u|<=1, >1) gives
    E e^(±theta V) <= 1+C theta^r exp(C eta N theta) <=1+C' N^(-r+(r-1)/2) (log N)^r
if C' chosen so C/C'≤1/2. Therefore the mgf for any prefix up to n≤N+2 is 1+o(1) uniformly in prefix length. Chernoff and union bound over ≤N+2 prefixes yield
    P(max_(k<=N+2)|sum_(i<=k)(H_(N,i)-EH_N)|>s N)
      <= C N^(1-c_r s/eta).
For any desired exponent B>0 and fixed s, choose eta>0 sufficiently small. This proves arbitrary inverse polynomial concentration on the event all contributing increments truncated. It also applies to sums with one fixed designated index omitted, uniformly over choices; if one union over N or N² choices needed, choose B larger. Relevant variables are Z (signed width), centered split difference D=I-r/2 for one face and zero on SE, and each original step coordinate truncated by removing faces of width>eta N. Each has finite r-th moment since P(R>x)=O(x^-alpha L(x)). For D the truncation mean exactly zero by symmetry. This proof does not assume exponential moment of original variables or finite variance.

## 6. Excluding zero/one macroscopic face

Fix sufficiently small eta relative to delta, chosen using §5 for exponents greater than 2alpha+10.

**No giant:** If all widths<eta N then (T) requires signed label sum near zero instead of its mean -2delta n. Under the truncated variable (removing larger faces) expectation tends -2delta. By §5 probability free event is O(N^-B) with B as large as needed. Use (CT) with absolute brackets≤1, divide by polynomial (LB); conditioned event probability→0.

**One giant but small width (e.g. r<delta N):** Designate the unique giant index. The remaining truncated label sum must make an atypical positive deviation ≥delta N/2 from its mean (large n). Uniform §5 and union bound over n possible giant positions (drop restrictions on giant probability to upper bound) yield O(N^-B), choose B sufficient. Again (CT)+(LB) make this branch negligible.

**One giant r≥delta N:** Given labels and (T), let F_rest be pmf of remaining split sum. The near-center adjacent difference in (CT) is exactly
    F(I)-F(I-1) = [F_rest(I)-F_rest(I-r-1)]/(r+1), I=E_0-k_j.
Both residual target arguments differ from the residual center (W-r)/2 by r/2+O_(b,c)(1), hence magnitude≥delta N/3 for large N. Thus absolute bracket ≤ (2/(r+1)) times conditional probability that the other splits' centered sum deviates by ≥delta N/3. All other widths<eta N; summing over labels with (T) only decreases upper bound after dropping (T), and the residual split event is the truncated D-sum event of §5, conditioned only on excluding designated index. Union over designated index, drop giant probability if desired; choose eta sufficiently small for O(N^-B). Use (CT)+(LB). This excludes one giant as well. Combined with three-giant bound, for sufficiently small fixed eta there are exactly two widths≥eta N with probability tending1; for arbitrary smaller eta meeting the same bounds, the same conclusion holds. In particular the third-largest width/N→0 in probability by §4 alone.

## 7. Uniform cumulative drift after removing the two giants

Under the original *conditioned* N-step law, let R_N(t) be vector sum of steps through floor(Nt) with widths<eta N (include SE) and giant steps replaced by zero. By §5 with H each coordinate, truncated mean→(delta,-delta). For every fixed tolerance s>0, choose eta>0 small enough so that unconditional probability
    sup_(0<=t<=1) ||R_N(t)/N -(delta t,-delta t)||>s
is O(N^-B) with B so large that dividing by (LB) still →0 (slowly varying L cannot overcome any fixed positive exponent). This direct transfer uses the iid bridge identity, no CT needed for order-sensitive event. We know from §4 and §6 that for this eta exactly two giant faces with probability tending1. Let their times divided by N be t_1<t_2, and normalized splits (i_1/N,j_1/N),(i_2/N,j_2/N). Then path equals initial fixed boundary + R_N(t) plus the jumps (-i_l,j_l)/N lying before t.
- Immediately before first giant, y≥0 and R_N,y≈-delta t_1; thus t_1 ≤ (s+o(1))/delta. Its horizontal decrement i_1/N≤pre-jump x≤delta t_1+s+o(1)≤2s+o(1).
- Immediately after last giant, horizontal x≥0, grows in remainder with approximate slope delta and ends c/N=o(1): 0≤x(after last)≤-delta(1-t_2)+2s+o(1), so 1-t_2≤(2s+o(1))/delta. Its vertical increment j_2/N≤ y(after last) = delta(1-t_2)+2s+o(1)≤4s+o(1).
- Endpoint identities give (i_1+i_2)/N=delta+O(s)+o(1) and (j_1+j_2)/N=delta+O(s)+o(1), since R_N(1) differs drift by s and boundaries fixed. Thus i_2/N and j_1/N approach delta, and both giant widths approach delta, by taking arbitrary s↓0 and eta accordingly.
Choose s so t_1<epsilon and t_2>1-epsilon. For all intermediate times path = R_N(t)+first jump + initial boundary. This gives uniform deterministic interior convergence as asserted. Although eta may depend on desired s, since with probability tending1 these are the only two widths exceeding eta N and each width near delta>0, they are necessarily the largest two. Taking arbitrary s proves convergence in probability of their widths, times, split proportions; third max follows §4.

## Scope and credit

This proves an explicit macroscopic characterization whenever there is positive drift at finite radius and pointwise regularly varying per-split q_r exponent -alpha-2, alpha>1. It uses the exact BFR Cor.3.3 polynomial filtering and new two integrations by parts from stable partition companion, plus elementary discrete uniform finite differences and independent truncated concentration. It does not assume known noncritical rare-event asymptotics for the quadrant; the probability comparison (LB) and matching exponents rigorously control relevant events. No full sharp partition asymptotic, no subleading fluctuations, no arbitrary irregular q, no end-to-end Lean or novelty-priority assertion. Independent specialist adversarial review requested. The original broad K147 arbitrary-exceptional clause remains partial even with this large additional class.

## Corollary: no nonzero full-interval J1 scalar limit for this noncritical family

For these regular noncritical weights, any deterministic positive scalar normalization c_N with tight full-interval cadlag contour law must satisfy N/c_N→0. Indeed if along a subsequence N/c_N→∞, the positive deterministic interior value at t=1/2 divided by c_N diverges in probability. If N/c_N stays bounded above and below away from zero, extract a subsequence where it tends l>0. For every fixed small time t>0, the scaled y coordinate tends l delta(1-t), while at t=0 it is b/c_N→0. This violates the necessary initial endpoint tightness in D[J1] (every path starts right-continuously, and tightness implies its sup oscillation on [0,t] tends to zero in probability uniformly as t↓0). Therefore all tight subsequences force N/c_N→0. Since each original coordinate is bounded by O(N+ b+c) deterministically from the face-degree budget and edge count, that normalization gives identically zero uniform limit. This is stronger than merely saying the N-scaled paths lack continuous limit: no deterministic scalar full-interval J1 normalization gives a nonzero limit in this class. The nontrivial interior macroscopic deterministic profile remains as in the theorem.
