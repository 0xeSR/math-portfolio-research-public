# K126: exact transfer-matrix law of a rank layer given all others, and an actual cap-conditioned inverse-edge CDF

New finite identity supplement to rank-layer surgery; not a macroscopic convergence theorem. Any product Bernoulli field on [1,X]×[1,Y] with arbitrary p_xy∈(0,1), strict increasing-both-coordinates chains, cap B={D(X,Y)≤M}. In K126 these p_xy=r_xy² are periodic; no multiplicativity of Bernoulli odds p/(1−p) assumed, unlike a naive dual RSK Schur-measure argument. This gives a different exact way to access the missing inverse-edge distribution: a one-dimensional transfer conditional on a random environment of all other rank labels. The unresolved step is asymptotic analysis of that random environment under the actual cap and coupling to speed-n axis weights.

## 1. Exact conditional rank layer

For a successful site v, let original rank r(v) be max chain length ending at v. Choose integer 1≤k≤M. Observe the field obtained by deleting all successes of rank k, **retaining the original rank labels of the remaining successes**. Call this data L. It is finite measurable, realized only by actual capped fields. Let fixed successes carry these labels. For each vacant site v (i.e. not a fixed success), declare it eligible if

1. when k>1 there exists a fixed rank k−1 site u strictly below v in both coordinates;
2. there is no fixed predecessor u<v of rank ≥k;
3. there is no fixed successor w>v of rank ≤k.

Let E be the eligible set. A subset A⊆E gives exactly the possible rank-k completions of L if and only if

- A is an antichain for the strict product order;
- each fixed success w of rank k+1 has at least one predecessor v∈A.

Necessity follows from rank increase and existence of a predecessor with immediately preceding rank for every site of label≥2. For sufficiency, label A by k. All strictly comparable success labels now strictly increase: fixed/fixed inherited, A/A incomparable, mixed pairs protected by eligibility. Every success with rank label j≥2 has a predecessor exactly j−1: for j=k use condition1, j=k+1 use coverage requirement, and all other labels use the inherited fixed predecessor (whose label j−1 is not k). Induct on label to construct a chain of the stated length, while all chains ending at a site cannot be longer because labels strictly increase by at least one positive integer. Hence these labels are exactly the true ranks. Cap preserved because all labels≤M. This proves complete characterization of inverse image of L, not just some necessary constraints.

Put odds w_v=p_v/(1−p_v). Product-law weights of completions with fixed successes differ by exactly ∏_{v∈A} w_v, since all other vacant sites are zeros. Conditioning additionally on B makes no further factor, because all completions of L are already capped. Thus the conditional law of A is the weighted antichain law with above coverage constraints, normalized by its finite partition sum Z(L)>0.

## 2. A finite exact 1D transfer of size X+1

Scan rows y=1,...,Y, increasing y. State b∈{1,...,X+1} before a row is minimum x among previously chosen A sites, or sentinel X+1 if none. A strict antichain allows positions in the next row exactly at x≤b (equal x allowed because order is strict). Given b and eligible row set E_y, pick any subset of its sites with x≤min(b,X); its new state j is min(b, smallest chosen x). For the fixed-rank-(k+1) sites in current row y, define c_y as their minimum x coordinate, or X+2 if none. The coverage condition at that row is equivalent to b<c_y: all predecessors must lie on earlier rows, and existence with x smaller is exactly a test on earlier minimum b. Hence the (X+1)×(X+1) row transfer T_y from b to j is zero if b≥c_y, or if j>b. Otherwise its entries are

- for j=b: `1+1_{b∈E_y}w_(b,y)` (empty selection, or selection only b; the sentinel is never in E_y);
- for j<b: `1_{j∈E_y} w_(j,y) ∏_{x∈E_y : j<x≤min(b,X)} (1+w_(x,y))` (choose the minimum j, optionally any larger eligible rows positions up to b).

This is exact: choices in equal row have no mutual comparability, and state b suffices to enforce all earlier constraints. With row vector e_{X+1} at sentinel, column vector 1 at final unrestricted state,

`Z(L)=e_{X+1} T_1⋯T_Y 1`.

For a prescribed exclusion set K of possible rank-k sites, replace E_y by E_y\K and keep all c_y. This computes Z_K(L), the weight of completions avoiding K. In particular conditional probability of no rank-k success in a given prefix Q is `Z_Q(L)/Z(L)`. Transfer entries are positive rational functions of the p odds when p rational; summation can be performed in polynomial many arithmetic operations O(Y X³) by naively forming matrices, faster using row products. No optimization/sampling assumption.

## 3. Apply to the exact inverse CDF

For each prefix q=(x,y), D(q)≥k iff at least one rank-k success exists in the prefix. One direction is immediate from the site rank; the other follows from a maximal prefix chain of length m≥k with ranks exactly1,...,m, so it contains rank k. Thus for valid q, 1≤k≤M,

`P(D(q)≤k−1 | B, L)=Z_Q(L)/Z(L)`.

For the K126 inverse exit at one axis source, put q_h=(X−Z−h,Y−h) with valid coordinates and 0≤h≤M. The feasible set is an initial integer interval: reducing both prefix dimensions by one decreases strict-chain length by at most one, so D(q_h)+h is nondecreasing in h. At h=0 it is ≤M by the cap. Let H be maximum feasible h. Then for h≥1 with k=M−h+1, and L the fixed-rank data specific to that k, the exact tail law is

`P(H≥h | B) = E[ Z_{Q_h}(L)/Z(L) | B ]`.

At h=0 probability1. The probability mass function follows by consecutive tail differences. This is an *actual cap-conditioned inverse-edge law* expressed as a conditional transfer ratio, unlike a synthetic deterministic field. It is pointwise exact for arbitrary p and cap and uses only the rank data in the given reference Bernoulli model. It is not a closed deterministic PF asymptotic because the matrix dimension grows with X and the environment L remains distributed under the cap. It may provide a direct route to analyze contact-zone rank strips or prove monotonic constraints, and identifies exactly which local edge information is missing from full-chain convergence. No claim of macroscopic resolution, no principal Lean claim.
