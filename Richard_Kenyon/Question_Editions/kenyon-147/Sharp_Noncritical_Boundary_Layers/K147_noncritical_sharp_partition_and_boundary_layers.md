# K147: sharp two-ended partition and independent microscopic boundary layers in the regular positive-drift family

**New written sharpening of K147_positive_drift_regular_two_giant_faces.md, submitted for independent review (subsequent independent internal review passed at the precise stated scope).** Same law/assumptions, delta>0, q_r~kappa r^(-alpha-2)L(r), alpha>1. The earlier theorem proves exactly two macro faces of widths delta N+o_P(N), pure first/last and deterministic interior profile. Here identify the exact positive leading partition constant, and show both macro faces' distances in steps from their respective endpoints are tight (O_P(1)), with explicit independent distributions for the finite prefix/suffix, small split and giant jump. No higher-dimensional graph-metric assertion, no arbitrary irregular tails.

## 1. Negative-drift vertical local deviation and quadrant survival

Let Y>=-1 be vertical iid increment of mean -delta<0, d_j=P(Y=j)=sum_(r>=j)q_r~ kappa/(alpha+1) j^(-alpha-1)L(j). For every fixed positive integer m, prove
    P(sum_(i=1)^n Y_i=-m) ~ n d_floor(delta n).                      (LD)
Choose eta>0 small relative to delta. With no increments ≥eta n, the total requires positive deviation delta n; the truncated finite-r exponential bound already proved in companion §5 makes its probability o(n d_floor(delta n)). With ≥2 such increments and fixed total, designate two indices, condition on every value except one of these: first's tail probability O(n^-alpha L(n)), the second's forced local mass on [eta n,O(n)] is O(n^-alpha-1 L(n)). The upper restriction O(n) follows from Y>=-1 and fixed total. Union over n² yields O(n^(1-2alpha)L(n)^2)=o(n d_floor(delta n)), alpha>1. For exactly one designated giant, its value is forced to -m minus sum remaining Y. By LLN, latter sum/n→-delta; max of remaining Y/n→0 in probability (integrable tail, or n P(Y>eta n)→0). Thus giant mass divided by d_floor(delta n)→1 in probability by regular variation, and on giant≥eta n this ratio bounded by a constant because forced value ≤n+O(1) (again Y>=-1). Dominated convergence yields d_floor(delta n)(1+o(1)) for each designated index; disjointness makes n times this. This proves (LD), including all fixed m.

BFR Proposition7.2 for start (0,b) says quadrant survival corresponds exactly to disjoint union of half-plane words starting (0,b') for b'=0,...,b and ending Y=0. Appending the final e step (probability p) gives first passage of Y to -(b'+1) at time N+1. Dwass/general cycle lemma gives probability m/(N+1) P(sum_(i=1)^(N+1) Y_i=-m) for m=b'+1, no independence assumptions besides iid exchangeable. Consequently the exact identity
    P_(0,b)(tau>N) = 1/[p(N+1)] sum_(m=1)^(b+1) m P(sum Y_(N+1)=-m),
and by (LD),
    P_(0,b)(tau>N) ~ ((b+1)(b+2)/(2p)) d_floor(delta N).
The same for adjoint fixed y=(c,0) via swapping coordinates. In particular
    sum_(s>=0) (s+1) P_(0,b)(tau>s) <∞
because alpha>1 and local tail d_j RV exponent -alpha-1. This bound on **quadrant** survival (not merely survival of a negative-drift 1D walk) is crucial for the boundary-layer dominated convergence; the latter 1D survival can be too large.

## 2. Boundary sums and leading constant

Let rho(a)=P_a(one-dimensional X walk never enters negatives), a≥0. X has positive mean delta and increments bounded above by1; rho(a)>0 for all a since the running infimum is finite almost surely by strong law and a finite sequence of +1 steps (p>0) supplies buffer with positive probability. Define
    A_b = sum_(s>=0) E_(0,b)[ 1_{tau>s} sum_(i=0)^(X_s) rho(X_s-i) ].
This is finite because X_s<=s for x_start=0 and §1 weighted survival sum finite; positive since s=0 term rho(0)>0. The same A_c for reflected suffix.

Then the exact sharp asymptotic is
    P_N^+((0,b),(c,0)) ~ q_floor(delta N)^2 A_b A_c.               (Z)
Multiply by the KMSW tilt factor lambda^(b+c) C(lambda)^N for original partition. Since q RV exponent -alpha-2, the subexponential factor is explicit constant times N^(-2alpha-4)L(N)^2. This is stronger than the earlier polynomial lower bound, and unlike critical stable exponent 2+4/alpha, reflects two macroscopic rare faces.

## 3. Proof by positive enumeration of first and last giants

Fix a sufficiently small eta>0 from the earlier two-giant theorem. With conditioned probability→1, exactly two faces of width ≥eta N, both widths in a fixed window [0.9 delta N,1.1 delta N], with no other such faces. Call this event G_N. It is legitimate to asymptotically compute only G_N: P_N^+(G_N)=P_N^+(1+o(1)) by earlier proof, independently of the new constant (that earlier proof needed only the explicit lower bound).

For paths in G_N, let s be number steps before first giant, u number steps after second giant, middle length n=N-s-u-2≥0. Enumerate prefix and reversed-after-swap suffix as surviving iid quadrant words from (0,b) and (0,c), with their natural weights. If prefix ends at (x0,y0) and reversed-after-swap suffix ends at (y*,x*), the suffix's starting point in original coordinates is (x*,y*), nonnegative. The inverse reverse/swap preserves the step law. The first giant has horizontal decrement i∈{0,...,x0}; the second giant vertical increment j∈{0,...,y*}. Middle word iid sum (H,V). The remaining split sizes of giants are uniquely determined by requirement to bridge prefix/suffix:
    first giant (-i,J),  J = y* - j - y0 - V;
    second giant (-I,j), I = x0 - i + H - x*.
For fixed prefix/suffix and i,j, H/n→delta,V/n→-delta, so I/N,J/N→delta in probability. Both nonnegative with high probability; widths i+J,I+j lie in target window and ≥eta N. Also largest middle face width <eta N with probability→1 by n P(R≥eta N)→0, alpha>1; fixed prefix/suffix eventually have none.

The only middle viability conditions besides I,J≥0 are
    x0-i + X_mid(k)≥0 for all k,
    y*-j + (-Y_mid reverse partial)(k)≥0 for all k.
Indeed the post-first-giant vertical height equals y*-j-V, so nonnegativity all middle times is precisely the latter reversed condition. First and second giant endpoints are nonnegative when these are met, including I,J nonnegative. Prefix/suffix survival already imposed. As n→∞ the joint probability of the two middle conditions tends rho(x0-i)rho(y*-j): for fixed length L control only first L and last L increments, independent if n>2L. The chance either condition fails outside its respective L-prefix is bounded by the probability a positive-drift marginal ever goes below its fixed lower bound after time L, tending zero by strong law. Send L→∞. LLN and maximum width restriction have failure probability→0 so do not affect this middle limit.

Under window [0.9 delta N,1.1 delta N] the ratios q_(i+J)/q_floor(delta N), q_(I+j)/q_floor(delta N) are uniformly bounded by regular variation. For fixed prefix/suffix and i,j, their product approaches1 in probability on typical middle sums. Hence expectation over valid restricted middle, normalized by q_floor(delta N)^2, tends rho(x0-i)rho(y*-j).

To sum over all s,u,prefix/suffix,i,j for finite N, nonnegative summands are bounded by C times prefix and suffix weights for each i,j. Since X_s=x0<=s and after-swap suffix X_u=y*<=u, the total at s,u is bounded by
    C (s+1)P_(0,b)(tau>s) (u+1)P_(0,c)(tau>u),
summable on nonnegative integer pairs by §1. Use dominated convergence on this countable space (for any fixed s,u there are countably many finite words, total probabilities bounded; same i,j≤s,u). Terms not allowed because n<0 set zero. Obtain limit product sum A_b A_c. The enumeration is exact and positive: G_N gives unique first/last giant positions, surviving prefix/suffix, middle, and the small splits i,j; no double counting. Thus (Z).

## 4. Independent boundary-layer law

The same dominated-convergence proof with indicators of any specified prefix and small split i and any specified reflected suffix and j gives joint convergence in total variation on this countable state space (pointwise convergence of probability masses with total limit1). They are independent in the limit: probability of a particular surviving prefix word w of length s ending x0 and i∈[0,x0] tends
    weight(w) rho(x0-i) / A_b.
Suffix analog with A_c and j. This explicitly identifies both giant face locations as a tight O_P(1) number of steps from the respective boundary (tails vanish because finite layer masses sum to1). Also first giant horizontal size i and last giant vertical size j tight, stronger than o_P(N). The macroscopic other split sizes remain delta N+o_P(N), and deterministic interior contour theorem holds. If desired the middle on finite initial windows from each layer converges to positive-drift X walk conditioned never negative (rho-transform) and reflected independent counterpart, by identical disjoint-window argument; not needed for (Z).

This proof uses BFR combinatorial involution, classical cycle lemma, and earlier CT/mgf two-giant theorem, all credited, but derives partition leading constant and microscopic independence without any unproved stable cone LLT or local subexponential theorem (LD is proved directly above). It is a full characterization of giant condensation and leading weight in this regular noncritical class, not a characterization of all irregular q or ordinary graph metric. Independent review requested; no full principal Lean claim.
