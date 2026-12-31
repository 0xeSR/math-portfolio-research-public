# K021: general planar upper bound strictly below the universal multigraph bound
**Partial, not exact source resolution; written proof depending on Majchrzak v2.2 preprint comparison lemmas, exact finite rational checks and independent root written review.**

The strongest result (strengthened in §6) is that every connected planar multigraph G with m edges has
tau(G) <= B''^m, where B'' = sqrt(27/8) exp(-3/500) = 1.826127605319249... . Sections 1–4 and §5 give intermediate bounds.
This improves the universal constant sqrt(27/8) = 1.837117... but does not reach the square-grid constant exp(2 Catalan/pi) = 1.7916... . No global priority claim.

Source used: Filip Majchrzak, *Spanning trees per edge*, v2.2 (30 Nov 2026), DOI 10.5281/zenodo.24683614, a public preprint with some formal verification and no claimed expert peer review,
https://raw.githubusercontent.com/kosza123/flow-certificate-thresholds/main/spanning-trees-per-edge/paper/spanning_trees_per_edge.tex
(specifically the universal-cover comparison proof and per-edge inequality). The new step uses planar face return excess together with Euler's degree constraints on primal and dual.

## 1. Retaining the return excess
Let C consist of connected loopless multigraphs of minimum degree at least 2 and no adjacent degree-2 vertices. Put L=(1/2)log(27/8). Let P be the simple random-walk matrix (edge choices counted with multiplicity), and p_k^cov(v) the probability of return to the corresponding lifted vertex on the universal covering tree. Majchrzak's uniform decay bound gives p_k^cov(v) <= 7 (100/101)^k for C. Define Phi = sum_v log d_v - sum_v sum_{k>=1} p_k^cov(v)/k; it is the sum of his edge terms E_e.

For K=1000m the matrix-tree expression, with nontrivial P-eigenvalues lambda, and log(1-lambda) <= -sum_{k=1}^K lambda^k/k + 1/(K+1), gives
log tau <= Phi + C1 - sum_{k=1}^{K} [tr(P^k)-sum_v p_k^cov(v)]/k
where C1=3+log(500). Indeed the omitted universal-cover tail is <= n * 7 * sum_{k>K}(100/101)^k/k < 1; H_K-log(2m) <= 1+log(500); and (n-1)/(K+1)<1. Cover returns are a subset of walks returning downstairs, so each trace deficit is nonnegative. The same comparison as Majchrzak, but retain its nonnegative trace deficits. In particular K exceeds the length of every face.

## 2. Degree charges
Majchrzak's per-edge comparison, with a=min endpoint degree and b=max endpoint degree, gives E_e <= F_a^*+F_b^* for 3<=a<=b<=119, where F_d^* is the maximum of
f_d(r)=(9/16)log(1+r)+(1/16)log(r)-(1/d+1/8)log(r+1/d)
on 0<r<=R_d^*=(9d-1)/(d(3d+1)).
The maximum is among R and min(1/8,1/(d-2)) if the latter lies in range; differentiation gives the two roots and confirms the smaller is the local maximum. F_4^*=L/2.

Set c_2=c_3=.009, c_4=0, c_5=.0014, c_d=.003 for d>=6. The exact rational checks in verify_planar_bound.py show f_d(r)<= L/2 - c_d for every listed candidate for all d=3..119 except 4. Indeed exp(16d[L/2-f_d(r)]) is the rational
(27/8)^(4d) (r+1/d)^(16+2d) / ((1+r)^(9d)r^d),
and the checker verifies it is greater than (1-x/256)^(-256)>=exp(x), where x=16d c_d<256.
For a=2,b<=119 the source's certified numerical bound E_e<.230041+.304973=.535014 is below L-c_a-c_b.
For b>=120 the certified source bound E_e<.048791+.428705+.116116=.593612 is below L-c_a-c_b since L>.608 and c_a+c_b<=.012.
Hence Phi <= mL - sum_v d_v c_{d_v} throughout C.

Suppose both planar G and its geometric dual G* belong to C. Write D=sum_{v:d_v!=4} d_v and D*=the analogous dual sum. Euler gives n+n*=m+2 and the total of d-4 over both vertex sets is -8. For d!=4,
d(c_d-.0026) >= -.006(d-4)
by direct substitution for d=2,3,5 and nonnegativity of the left side for d>=6. (d=4 contributes zero to both terms.) Therefore the combined degree penalty is >= .0026(D+D*)+.048.

## 3. Face return deficit
Call a face good if every vertex along its boundary is degree 4. The oriented boundary of any face is a closed walk in the edge-identified multigraph. Its successive darts never immediately reverse because minimum degree >=2. For a good face of length ell, choose any of its ell starting darts; each walk, and its reverse, contributes 4^(-ell) to tr(P^ell), but does not close on the universal covering tree. These walks are all distinct within that length: the face permutation partitions all darts, and forward vs reverse walks cannot agree since the two successors in the cyclic order at degree 4 differ. This remains true for non-simple boundary walks. Thus the return deficit from good faces alone is at least 2 sum_good 4^(-ell) after division by k.

Put t=D/m. There are at most (2m-D)/4+D/2 vertices. Euler implies at least m/2-D/4+2 faces, at most D of which are bad because there are D bad-vertex corners in total. There are therefore at least m/2-(5/4)D+2 good faces, whose total length is at most 2m-D. Integer-convexity yields, for every positive integer ell,
4^(-ell) >= (22-3ell)/16384
and
4^(-ell) >= (25-3ell)/65536.
These are the secant lines through consecutive points ell=6,7 and 7,8 respectively; outside their intervals they are lower bounds by convexity. Summing with the preceding counts and dropping positive constants gives
sum_good 4^(-ell) >= m max{(5-(49/2)t)/16384, (13/2-(113/4)t)/65536}.
Thus the degree-plus-return charge per edge (using the averaged combined degree penalty) is bounded below by the minimum over t>=0 of
q(t)=(13/5000)t+2 max{(5-(49/2)t)/16384, (13/2-(113/4)t)/65536}.
The slopes have opposite signs and the crossing is t=6/31. At this point q=10609/19840000 > 1/1900, exact rational arithmetic. Applied to the primal and dual and averaged (tau(G)=tau(G*)), this proves log tau <= m(L-1/1900)+C1.

## 4. Removing the additive constant and reductions
For G and G* in C, wedge r copies of G at a chosen vertex and embed them in separate sectors of a chosen incident face. The dual is the wedge of corresponding copies of G* at the chosen incident face. Both graphs still belong to C: the glued vertex's degree only increases, and other degrees and all edges are unchanged. The spanning-tree count of the wedge is tau(G)^r. Thus applying the preceding inequality and dividing by r then taking r->infinity removes C1.

Finally induct on m for all connected planar multigraphs, starting at m=0. A loop deletion or bridge contraction preserves tau and reduces the edge count. The same reductions can be performed in the planar dual since tau is unchanged under duality. If either graph is a cycle of length k>=2, its tree count k<=B^k because B>sqrt(3) and k<=3^((k-1)/2) for k>=3 by induction (successive ratio <=4/3<sqrt(3)); k=2 separately. For a non-cycle with adjacent degree-2 vertices, extend their chain maximally, yielding k>=3 edges. If the endpoint vertices are distinct, replacing that chain by one edge leaves a smaller connected planar multigraph G'; trees of G' containing the replacement edge have exactly one extension, and trees omitting it have exactly k extensions. Hence tau(G)<=k tau(G')<=k B^(m-k+1)<=B^m. If both ends are the same vertex the attached cycle contributes the factor k and deleting its k edges leaves smaller G', so tau(G)=k tau(G')<=B^m. If neither graph has any reducible structure, both are in C and Section 3-4 apply. Disconnected graphs have tau=0.

Conclusion: a strict general planar upper improvement relative to the cited universal bound, not a claim of global priority, an exact value or a Lean proof.

## 5. Stronger weighted-face extension (supersedes constant in opening statement)
The preceding argument can be sharpened to B'=sqrt(27/8) exp(-3/800). This is still not the exact square-grid conjecture.

First, use the enhanced degree charges c_2=.028, c_3=.009, c_4=0, c_5=.0014, c_6=.003, c_d=.0055 for d>=7. In Case A the same exact rational checker passes all candidates. In Case B even the increased charge sum <=.037 is smaller than L-.535014. In Case C with a=2, the source shows H_2 decreases everywhere, so H_2(s)<=log(2)/2+1/16<.409074; hence E_e<.048791+.409074+.116116=.573981 < L-.0335. For a>=3 the existing Case C constant .593612 allows c_a+c_b<=.0145 because L>.60815. Thus Phi<=mL-sum_v d_v c_{d_v} for the enhanced charges.

In the primal and dual (both in C), call a face good if all its incident vertices have degree at most 50. In C no face boundary consists solely of degree-2 vertices: every dart would otherwise join two degree-2 vertices. Thus its two orientations both yield distinct walks as in Section 3, even when certain incident vertices have degree 2, since at at least one vertex the two cyclic successors differ. Every good face contributes two times exp(-S_f) to the retained return deficit, where S_f=sum of log d_v counted over all its corners.

Use the supporting line exp(-S) >= eta(1+s-S) with s=29/5, eta=exp(-s). Across primal and dual together let D_H be the total incidence degree on vertices of degree >50. The total number of faces is m+2, and at most D_H faces are bad. The sum of S_f over good faces is at most the sum of d_v log d_v over all vertices of both graphs of degree <=50. Consequently, after averaging the two trace inequalities, the total charge against m L is bounded below by
    eta(1+s)(m+2) + sum_{v over both graphs} d_v [c_d/2 - eta h_d],
where h_d=log d when d<=50 and h_d=1+s otherwise.

Write a_d=c_d/2-eta h_d and beta=.064. The exact rational interval checks in verify_planar_weighted.py show
    a_d >= a_4 + beta (1/d-1/4)
for every d>=2. The checker covers d=2..51; the left side is constant for d>=51 and the right side decreases. The interval formulas are rational Taylor bounds for log and exp with explicitly bounded positive tails. The d=4 case is equality by definition. Now the sum of degrees in primal and dual is 4m, while the total number of vertices is m+2. Thus summing this per-degree bound gives a charge >= m eta(1+s-4 log4)+2eta(1+s)+2beta.
The exact checker verifies eta(1+s-4log4)>3/800. Dropping the positive additive term, the same wedge and induction as before prove tau(G)<=B'^m, because B'>sqrt(3).

This stronger argument is based on the same credited Majchrzak preprint and no global novelty or priority claim is made. The extension's exact finite inequalities are verified by Fraction arithmetic; separate root written review passed.

## 6. Stronger weighted nonbacktracking extension (supersedes §5)
The same credited input permits a further improvement to
    B''=sqrt(27/8) exp(-3/500)=1.826127...
with all preceding strict degree charges unchanged. Independent root review of all Section 6 mathematical steps PASS. Here the entropy comparison is sharpened via an exact parameter-dependent dart determinant identity rather than direct face-walk returns.

### 6a. Weighted dart determinant
For G in C fix 0<z<1. For each dart e=(u,v), let h_e(z) be the probability-generating function of the first hitting time of the adjacent lift v from u in the universal cover. Write bar e for reversal. The credited recursion and definitions are
    h_e=z/(d_u-z sum_{f:head f=u,f!=bar e} h_f),
    P_u=d_u-z sum_{f:head f=u} h_f,
    q_e=h_e h_bar,
    h_e/(1-q_e)=z/P_u.
All quantities depend on z. Define the weighted nonbacktracking matrix B on darts by B_{e,f}=h_f if head(e)=tail(f) and f!=bar e, and zero otherwise. Define U_{e,v}=1_{head(e)=v}, V_{v,e}=h_e 1_{tail(e)=v}, and R_{e,f}=h_f 1_{f=bar e}, so B=UV-R. The matrix I+R is invertible by q_e<1; its determinant is the product over undirected edges of 1-q_e. The matrix determinant lemma gives
    det(I-B)=det(I+R) det(I-V(I+R)^(-1)U).
In the second determinant the diagonal at u is 1+sum_{e:tail u}q_e/(1-q_e)=d_u/P_u, using the last recursion identity. Each directed edge u->v contributes off-diagonal -h_e/(1-q_e)=-z/P_u. Therefore
    det(I-B)= [prod(1-q_e)] det(D-z A)/prod P_u.
With Xi(z)=sum log P_u -sum log(1-q_e), in the notation of Majchrzak, this gives
    log det(D-z A)=Xi(z)+log det(I-B).

To expand the last determinant, let r=(I+R)^(-1)U1. Then r_e=(1-h_bar)/(1-q_e)>0, and (Vr)_u=z/P_u *(d_u-sum_{f:head f=u}h_f)=1-(1-z)d_u/P_u <1. Hence Br=r-U(1-Vr)<r entrywise. Conjugating B by the diagonal matrix diag r gives a nonnegative matrix with every row sum <1. Its spectral radius is <1, so
    log det(I-B)=-sum_{k>=1} tr(B^k)/k.
This is an absolutely convergent series of nonnegative trace terms with a minus sign (the determinant is positive by the displayed identity). The credited cover argument gives Xi(1)=Phi and Xi(z)-Phi<=3n(1-z), since -Xi'(z)=sum_u (sum incoming h)/P_u<=3n. All h_e(z)<=3/4 and P_u>=d_u/4 by the source's a priori lemma.

By the normalized matrix-tree identity, det(D-z A)>=2m tau(G) (1-z) z^(n-1); each nontrivial eigenfactor 1-z lambda >= z(1-lambda). Thus
    log tau(G) <= Phi + 3n(1-z)-log(2m(1-z))-(n-1)log z -sum_{k>=1}tr(B^k)/k.
Choose z=1-m^(-2) for m>=2 (the relevant C graphs have m>=2). The additive terms here are O(log m) uniformly in G, since n<=m. Such terms vanish under the wedge amplification already proved in §4.

### 6b. Face weights including excursions
Retain only oriented facial walks of faces all of whose vertices have degree <=90. The same distinctness argument as in §5 applies, because at least one vertex has degree >=3. The trace sum counts the product of h_e along each orientation and each cyclic start; division by length cancels the number of starts. In contrast to simple random-walk weights, h_e includes excursions in the cover between adjacent vertices.

The immediate-step bound h_f>=z/d_tail(f) in the hitting recursion shows
    -log h_e <= log d_u-log z-z^2 b_e,
    b_e=(1/d_u) sum_{f:head f=u,f!=bar e} 1/d_tail(f).
Indeed log(1-x)<=-x. Also 0<=b_e<=1/2 and the upper bound on -log h_e is nonnegative. Across all darts with tail degree <=90, summing b_e gives
    sum_{u:small}(1-1/d_u) sum_{v~u} 1/d_v
      >= (3/4)n - (3/8)D_H - (1/8)(2n_2+n_3),
where D_H=sum degrees on high vertices, and n_j are counts by degree.
To verify: the unweighted double sum over ALL vertices is exactly n; dropping high-tail darts loses at most D_H/2 because neighbors have degree >=2. Replacing 1-1/d_u by 3/4 loses at most (4-d_u)/8 at a degree-2 or degree-3 vertex, because its neighbor reciprocal sum is at most d_u/2. At all other small vertices the replacement only decreases the sum.

For the primal and dual together, the number of good faces is >=m+2-D_H (D_H now combined). Apply the exponential supporting line exp(-S)>=eta(1+s-S) separately to the cost S=-sum_e log h_e of each oriented good facial walk, with s=29/5, eta=exp(-s). Averaging the primal and dual trace sums, the two orientations cancel the factor 1/2 and the sum of costs over good darts is at most the corresponding sum over ALL small-tail darts because the displayed upper bound on each cost is nonnegative. Replacing -log z by zero and z² by one changes that upper estimate by at most 12m(1-z) across both graphs, since there are 4m darts, z>=1/2, and b_e<=1/2. Combined with the preceding b_e bound and degree penalty from §5, the total charge in the averaged inequality is at least
    eta(1+s+3/4)(m+2)+sum_{v of both graphs} d_v a_d -12 eta m(1-z),
where a_d=c_d/2-eta h_d and
    h_d = log d + max(0,4-d)/(8d)  for d<=90,
    h_d = 1+s+3/8                      for d>90.
The exact Fraction checker verify_planar_nb.py proves
    a_d >= a_4 + beta (1/d-1/4)  with beta=1/16
for d=2..91, hence all larger d by monotonicity of the right side and constant left side. Thus the charge is at least
    m eta(1+s+3/4-4 log4) + positive constants -O(1/m).
The checker proves eta(1+s+3/4-4log4)>3/500. As in §4 the additive O(log m) is removed by wedge amplification. The induction reductions still apply since B''>sqrt(3).

This version uses the credited input plus an elementary weighted dart determinant identity and exact finite degree bounds. Its independent root written review passed; it is independently reviewable from these details and is not represented as fully Lean-verified, as the exact source extremum, or as globally novelty-verified.

**Prior-literature correction:** The separately credited Majchrzak December 15, 2026 preprint gives the stronger general planar rate 1.804993720^m; this portfolio bound is weaker. See [the prior-rate verification and attribution](../Prior_Planar_Bound_Attribution/K021_prior_planar_rate_check.md).
