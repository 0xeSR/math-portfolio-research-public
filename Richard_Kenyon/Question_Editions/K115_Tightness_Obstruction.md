# K115 — Why height convergence alone does not give Peano-path convergence

**Dec 28, 2026. Additional proof note.** This is an obstruction to one proposed proof route, not a counterexample to the Gibbs-measure scaling conjecture.

## A bounded-height snake

Use doubled coordinates on a square with 0 <= x,y <= m=2n. Assign every even-even face center height zero and every odd-odd interior face center height +1. Keep exterior white heights -1 on top/bottom and +1 on left/right, as in the original boundary convention. All height differences along face adjacency are exactly one.

At a horizontal site (odd x, even y), the interior cyclic heights (E,N,W,S) are (0,1,0,1). The two rises correspond under the manuscript's bending convention to the north and south edges. At the bottom they instead select north and east; at the top they select west and south. At a vertical site (even x, odd y), cyclic heights are (1,0,1,0); its selected edges are north and south, including at the left and right boundaries. Thus the entire ordered tour runs up column zero, across one step, down column one, across one step, up column two, and so on. The number of traversed edges is (m+1)^2-1; every full column has m edges and displacement one after rescaling (duration 1/(m+2) in the equal-step clock). The height is uniformly bounded by one; nevertheless the path modulus of continuity at this time separation is at least one. Even with arbitrary increasing reparametrization onto [0,1], the m+1 full-column traversals occupy disjoint intervals, at least one of length at most 1/(m+1).

## Strip modification preserving smooth-field limits

Let h be any admissible square-ice configuration with the same pinned boundary and sup norm M, and let g denote the snake height above. Select a vertical strip S consisting of w interior doubled-coordinate columns and all face sites in those columns, from top to bottom. Work on the connected face adjacency graph (include pinned exterior faces). On this bipartite graph, the admissible heights have prescribed parity and adjacent differences of one. Define the distance envelopes

    L(v) = max_{s in S} [g(s) - d(v,s)],
    U(v) = min_{s in S} [g(s) + d(v,s)],
    h'(v) = min(U(v), max(L(v), h(v))).

Distance envelopes, minimum and maximum preserve the 1-Lipschitz property. All terms have the prescribed parity at v, because graph distances have fixed parity; thus adjacent heights differ by *exactly* one, not zero. Since g is admissible, L <= g <= U, and L=U=g on S. Every pinned boundary site is unchanged since h=g there. If d(v,S) >= M+1, then L(v) <= -M and U(v) >= M, so h'(v)=h(v). The number of changed sites is O(n(w+M+1)); the height difference is bounded by 2(M+1). For the usual cell-area interpolation, each fixed bounded smooth test f therefore changes by at most

    C ||f||_infinity (M+1)(w+M+1)/n.

The whole columns whose adjacent face heights fall in S follow the snake rule, including their boundary ends. Each is traversed as a contiguous top-to-bottom or bottom-to-top segment; they have pairwise disjoint interiors in the tour clock. If w tends to infinity, these columns alone force failure of path tightness under *every* increasing time reparametrization. But if (M+1)(w+M+1)/n tends to zero (for example w=n^(1/4), M=O(log^a n)), every smooth field test changes by o(1). Thus convergence in law of smooth field tests plus a sufficiently small sup-norm bound can be retained by legal configurations whose ordered paths are not tight. In a random ensemble the same statement holds when the error condition holds in probability. The transformed ensemble is not claimed to have uniform or six-vertex Gibbs weights.

A stronger probabilistic formulation needs no sup-norm bound. Assume the original ensemble satisfies sup_v E[h(v)^2] <= C log n. Clipping never moves a height past g(v), so |h'(v)-h(v)| <= A(v)=|h(v)|+1, and change requires horizontal distance r(v) from the strip to satisfy r(v)<=A(v). For r=0 use E A <= O(sqrt(log n)); for r>=1 use E[A 1_{A>=r}] <= E A^2/r <= O(log n/r). There are O(n) sites per doubled-coordinate column. Summing and multiplying the cell areas gives

    E|<h'-h,f>| <= C_f [w sqrt(log n) + (log n)^2]/n.

With w=floor(sqrt(n)), this tends to zero. By Markov's inequality and Slutsky's theorem every finite joint law of smooth tests in any original field limit is unchanged by the surgery. The usual logarithmic second-moment upper bound for zero-boundary uniform square ice follows by enlarging to a centered even box and absolute-height monotonicity (Duminil-Copin, Harel, Laslier, Raoufi and Ray, [arXiv:1911.00092](https://arxiv.org/abs/1911.00092), Propositions 2.2 and 4.8); the strip argument itself needs only the displayed uniform bound. In particular this separates height-field convergence from ordered-path tightness even under the same boundary values.

This rules out a deterministic proof of path tightness from smooth height-field convergence and ordinary height bounds alone. An estimate under the true probability law is essential. In particular, the proof of Gaussian locality of stopped hull sets does not supply a modulus of continuity for the ordered tours; nor does it identify the winding-dependent harmonic boundary value in the continuum conditional field.

## Preservation of the exterior harmonicity criterion

The clipping envelopes are fixed before sampling, so h'(v) is a deterministic pointwise function of h(v). For any bounded exterior observable A of h' supported outside the buffered disk used in the manuscript's exterior-mean condition, A is an admissible exterior observable of h. Uniformly over |A|<=1,

    |E[A <h', -Delta f>]| <= |E[A <h, -Delta f>]| + E|<h'-h, -Delta f>|.

The second term tends to zero by the strip estimate. Thus if the original ensemble satisfies the exterior-mean condition, the modified ensemble does too. Moreover, under uniform moment bounds E|h(v)|^p <= C_p(log n)^(p/2) for every fixed p, the same error converges to zero in every L^p: Minkowski gives the column sum with ||A 1_{A>=r}||_p <= ||A||_{2p}^2/r in place of the L^1 bound, with A=|h(v)|+1. The resulting rate is O_{p,f}((w sqrt(log n)+log^2 n)/n). Hence the field-test joint moment limits are preserved as well, under exactly those moment hypotheses. This exhibits a non-tight legal ensemble retaining not just smooth-field limits but also the exterior criterion used to obtain Gaussian locality. It identifies the need for an additional genuinely Gibbs-probabilistic estimate.

## An exponential bound for straight macroscopic excursions under the uniform law

The preceding modifications do not have uniform Gibbs weight. Under the actual uniform C=1 law, consider a fixed vertical straight-tour segment of L doubled-grid steps. At each interior face center of the segment whose two neighboring ice sites lie in the segment, both sites choose their north and south edges. If the center is black (even coordinate), the rise rule at either vertical ice site forces its two opposite-parity white faces equal and one higher than the common black height. The two sites together force all four surrounding white faces to be equal, with the central black height the lower permitted value. At an odd-coordinate white center the rule is reversed: all four black neighbors are equal and the white height is the upper permitted value.

Fix the opposite-parity configuration. Under uniform weight, all free centers of the chosen parity are conditionally independent, each uniformly choosing among its one or two admissible heights. If the four neighbors at a center are not equal, the straight segment event is impossible there; if they are equal, the event selects exactly one of two equiprobable extrema. The segment contains at least floor(L/2)-2 such interior centers, all of a single parity. Thus its probability is at most 2^{2-floor(L/2)}. Boundary pins can account for the omitted end centers. The analogous row statement follows from the rotated rise rules, or reflection in the diagonal and height-sign change preserving uniform weights. There are O(n^3) row and column subsegments, hence a union bound excludes any fixed-positive-length macroscopic straight run with exponentially small probability. This does not control thin excursions with many turns: their allowed face constraints and path entropy need a different estimate.

## Implication for the original problem

The 2017 paper (https://arxiv.org/abs/1605.06471) explicitly presents ordinary chordal SLE before giving the space-filling curve prediction. The existing manuscript disproves that literal law for the illustrated opposite-corner square. The corrected four-corner force-point law and whole-plane bulk convergence have not been proved or refuted here. K115 remains a restricted result.
