# Fat triangles on average: Erdős–Rényi graphs for all λ > 1, and expanders

[Overview](../README.md) · [Q6](../questions/Q6.md) · [Q7](../questions/Q7.md) · [Q8](../questions/Q8.md) · [Coverage](../VERIFICATION.md)

Revised 26 December 2026. Unrefereed.
Lean verifies Theorems 1, 2 and 3 in the scopes described in the [verification report](../VERIFICATION.md), the marked-point ladder inequalities and the four-point error inequality. Corollary 3 and Theorem 5 remain outside Lean.
For Theorem 2 the [direct argument](random_graph_proof.md) establishes the probability estimates and the result for every fixed λ > 1. See [ERComplete.sparse](../lean/ERComplete.lean) and [ERPaths.average](../lean/ERPaths.lean). The literature-based route in this note is an alternative.

Source of the questions: **[GY24]** A. C. Gilbert, J.-H. Yim, *Hyperbolicity, slimness, and minsize, on
average*, arXiv:2412.05746, Section "Discussion". Notation as in [GY24]: for vertices x, y, z, the
geodesic triangle Δ(x,y,z) uses a uniformly random geodesic for each side; ζ(x,y,z) and η(x,y,z) are
the expected slimness and minsize; E ζ_slim(G) and E η_minsize(G) average them over independent
uniform x, y, z.

Literature used in the alternative proof and extensions
- **[GY24, Lemma "Bounds on the size of neighborhood"]** in ER(n, λ/n), λ > 1: whp
  |Γ_r(w)| ≤ (r+1)² λ^r log n for all w and r. (The appendix proof was re-checked: the Chernoff
  exponent is ≥ 2λ^{r+1} log n since 3(2r+3)² ≥ 4(3r²+8r+6), and the union bound gives n^{2−2λ}.)
- **Typical distances in ER** (Bollobás–Janson–Riordan 2007, Thm 3.14; van der Hofstad, *Random
  Graphs and Complex Networks* Vol. 2): for fixed λ > 1 and two uniform vertices U, V, conditionally
  on both lying in the giant C_max, d(U,V)/log n → 1/log λ in probability. Also |C_max|/n → γ(λ) > 0,
  and diam(C_max) = O(log n) whp (Riordan–Wormald 2010).
  *Checked (Dec 2026):* the statement was compared with the source. BJR Theorem 3.14(iii) with the constant
  kernel κ ≡ λ (so ‖T_κ‖ = λ) gives ρ²n²/2 + o_p(n²) pairs at distance ≤ (1+ε) log n / log λ, and part (i) gives
  ρ²n²/2 + o_p(n²) connected pairs, which is exactly what Theorem 2 uses. The argument in §2′ is independent. Lean proves the estimates needed here, including the logarithmic diameter bound, by the [direct route](random_graph_proof.md).
- **[LP16]** Lubetzky–Peres, *Cutoff on all Ramanujan graphs*, GAFA 2016, Corollary 2: in a d-regular
  Ramanujan graph on n vertices, for every x, all but o(n) vertices y satisfy
  |d(x,y) − log_{d−1} n| ≤ 3 log_{d−1} log n.

## 1. A general lower bound

**Lemma 1 (colour counting; cf. [GY24, Lemma colors-count]).** Let H be a bipartite graph with sides U, V
whose edges are coloured, and let t(x) be the number of colours at x. Then some colour class has at
least |E|² / ((Σ_U t)(Σ_V t)) edges.

*Proof.* Let E_c be the colour classes, with U_c, V_c their endpoints. Then |E_c| ≤ |U_c||V_c|, so
|E| = Σ_c |E_c| ≤ √(max_c |E_c|) · Σ_c √(|U_c||V_c|) ≤ √(max_c |E_c|) · √(Σ_c |U_c| · Σ_c |V_c|),
and Σ_c |U_c| = Σ_U t. ∎

**Theorem 1.** Let C be a connected graph on N vertices, and let g be non-decreasing with
|Γ_r(w)| ≤ g(r) for all w ∈ C and r ≥ 0. Fix D ≥ 1 and let ρ be the fraction of ordered pairs (x, y) ∈ C²
with d(x, y) > D. Put N(δ) = Σ_{r≤δ} g(r) and T_D = Σ_{k+l≤D} g(k) g(l). For independent uniform
x, y, z ∈ C and any choice of the geodesic sides (fixed or random),

  P(minsize Δ(x,y,z) ≤ δ) ≤ 3ρ + (D + 1) N(δ) √T_D / N,  and the same holds for slimness with N(δ + 1).

*Proof.* Fix the geodesics, one per pair (a "path system"); a random choice is a mixture of fixed ones.
Fix z. Let H_z be the bipartite graph on C × C whose edges are the pairs (x, y) with
d(x,y), d(x,z), d(y,z) ≤ D and minsize Δ(x,y,z) ≤ δ, realized by p_x ∈ [y,z], p_y ∈ [z,x], p_z ∈ [x,y].
Colour (x, y) by p_z.
- p_z is within δ of p_y ∈ [z,x], so t(x) ≤ |N_δ([z,x])| ≤ (D+1) N(δ); likewise t(y) ≤ (D+1) N(δ).
- Every edge of colour c is a pair at distance ≤ D whose chosen geodesic contains c. The number of
  such pairs is ≤ #{(x,y) : d(x,c) + d(c,y) ≤ D} ≤ T_D.

By Lemma 1, |E(H_z)| ≤ √T_D · N (D+1) N(δ). Averaging over z, the fraction of triples with all three
distances ≤ D and minsize ≤ δ is at most (D+1) N(δ) √T_D / N, and at most 3ρ of the triples have a
distance > D. For slimness use [GY24]'s lemma: if Δ is δ-slim there is c ∈ [x,y] within δ + 1 of both
[x,z] and [y,z]; colour by that c. ∎

Since minsize and slimness are integers, E X = Σ_{δ≥0} P(X > δ), so lower bounds on the expectations
follow by summing.

## 2. Erdős–Rényi graphs: every λ > 1 (answers [GY24]'s first question)

[GY24] prove E ζ_slim, E η_minsize ≥ f(λ) log n for λ ≥ 4.67 only (the condition comes from a
diameter bound) and ask: "What happens if λ > 1 but is much smaller, perhaps approaching 1? ... can
we still expect the graph and its geodesic triangles to be Ω(log n)-fat? Or does it become truly
tree-like instead?"

**Theorem 2.** Fix λ > 1 and let C = C_max be the giant component of ER(n, λ/n). With high probability

  (1/2 − o(1)) log_λ n ≤ E η_minsize(C),  and  (1/2 − o(1)) log_λ n ≤ E ζ_slim(C) ≤ (1/2 + o(1)) log_λ n.

So the triangles are Ω(log n)-fat for every λ > 1, with leading constant 1/2 in base λ, the same
constant [GY24] obtain for random regular graphs in base d − 1. They do not become tree-like.

*Proof.* Fix ε > 0. Whp:
- the neighbourhood bound holds with g(r) = (r+1)² λ^r log n;
- |C| ≥ γ(λ) n / 2;
- the fraction ρ of pairs of C at distance > D := (1+ε) log_λ n is at most ε. (The expected fraction
  tends to 0 by the typical-distance theorem, so this follows by Markov's inequality.)

Then N(δ) ≤ (δ+1)³ λ^δ log n, and T_D ≤ (log n)² (D+1)⁶ λ^{D+1}/(λ − 1) = n^{1+ε} polylog(n). Theorem 1
gives P(minsize ≤ δ) ≤ 3ε + polylog(n) · λ^δ · n^{(ε−1)/2}. For δ ≤ S := ((1−ε)/2) log_λ n − 10 log_λ log n
the second term is o(1) uniformly. Hence E η_minsize ≥ (S + 1)(1 − 3ε − o(1)); likewise for slimness.
Let ε → 0 slowly.

Upper bound: any point of [x, y] is within ⌊d(x,y)/2⌋ of {x, y} ⊂ [x,z] ∪ [y,z], so slim Δ ≤ (max side)/2.
The max side is ≤ D except on a fraction ≤ 3ε of triples, where it is ≤ diam(C) = O(log n). ∎

*Simulation (evidence only, `../code/er_slim.py`, 60 triangles per row).* The ratio of mean slimness to
(1/2) log_λ n:

| λ | n = 10⁴ | n = 4·10⁴ | n = 1.6·10⁵ |
|---|---|---|---|
| 1.5 | 0.58 | 0.64 | 0.69 |
| 2 | 0.73 | 0.74 | 0.82 |
| 3 | 0.84 | 0.88 | 0.89 |
| 4.67 | 0.92 | 0.97 | 0.98 |

The ratio increases towards 1 at every λ, including λ near 1, where the finite-size correction is larger.

Not covered: λ = λ_n → 1 together with n (the critical window).

**Formal transfer.** [SphereDecay](../lean/SphereDecay.lean) bounds the error by (3⁷u² exp(u)/γ) L⁹ exp(−εuL/2) for u = log λ and L = log n / u. [GiantLimit](../lean/GiantLimit.lean) proves the limiting argument on finite distributions. [ERComplete](../lean/ERComplete.lean) supplies the size, growth, distance and diameter events for the actual law. The proof in §2′ below is separate.

## 2′. The typical-distance fact used in Theorem 2, proved directly

**Lemma.** Let λ > 1 and ε > 0. In ER(n, λ/n), whp all but εn² of the connected ordered pairs are at distance
at most (1+ε) log_λ n.

*Proof.* Let ζ(μ) be the survival probability of a Galton–Watson process with Poisson(μ) offspring.
1. *Exploration.* Explore the component of a uniform vertex u in breadth-first order. While at most ηn vertices
   have been found, each explored vertex has Bin(m, λ/n) new neighbours with m ≥ (1−η)n. For large n this law
   dominates a fixed law L_η with bounded support, whose mean λ_η and survival probability ζ_η satisfy
   λ_η → λ and ζ_η → ζ(λ) as η → 0 (truncate the Poisson((1−η)λ) law and remove a small mass).
   A supercritical process with bounded offspring grows like Wλ_η^r with W > 0 on survival. So with probability
   at least ζ_η − o(1) some sphere around u of radius r_u ≤ (1/2 + 2θ) log_{λ_η} n has at least n^{1/2+θ} vertices.
   Stop at the first such sphere. Degrees are O(log n) whp, so only o(n) vertices have been found.
2. *Second vertex.* Explore a second uniform vertex v in the same way, inside the unexplored vertices. This again
   succeeds with probability at least ζ_η − o(1), conditionally on step 1. If the exploration meets the first one,
   then d(u,v) ≤ r_u + r_v + 1. Otherwise the two last spheres are disjoint and the edges between them are
   unexposed, so there is no edge between them with probability at most (1 − λ/n)^{n^{1+2θ}} ≤ exp(−λn^{2θ}).
3. Hence P(d(u,v) ≤ (1+4θ) log_{λ_η} n + 1) ≥ ζ_η² − o(1). By the giant component theorem,
   P(d(u,v) < ∞) → ζ(λ)². So the probability that u, v are connected but farther apart is at most
   ζ(λ)² − ζ_η² + o(1). Choose θ and η small, and use Markov's inequality. ∎

## 3. Expanders ([GY24]'s third question, partly answered)

[GY24]: "Expander graphs. This is an important open question. There are negative results for the
usual definitions of hyperbolicity ... but we do not know about the average definition."

**Corollary 3 (Ramanujan graphs).** For every d ≥ 3 and every d-regular Ramanujan graph G on n vertices
(deterministically):
- E η_minsize(G), E ζ_slim(G) ≥ (1/2 − o(1)) log_{d−1} n;
- E δ_fp(G) ≤ 6 log_{d−1} log n + o(log n) = o(log n).

*Proof.* Use Theorem 1 with g(r) = d(d−1)^{r−1} and D = log_{d−1} n + 3 log_{d−1} log n. By [LP16],
ρ = o(1), and T_D ≤ C_d (d−1)^D = n·polylog(n), so the lower bound follows as in Theorem 2. For the
four-point bound: outside a fraction o(1) of quadruples, all six distances lie within
3 log_{d−1} log n of log_{d−1} n, which bounds δ_fp by the spread of the three pair sums, at most
6 log_{d−1} log n. Always δ_fp ≤ diam/2 ≤ (1 + o(1)) log_{d−1} n [LP16]. ∎

Together with [GY24] (random regular graphs, which are expanders whp: E δ_fp = o(ω(n)) for every ω(n) → ∞ but triangles
(1/2) log_{d−1} n fat), this gives the picture for the standard expander families: **in the four-point
sense they are hyperbolic on average (up to o(log n), and O(1) for random regular graphs); in the slim
and minsize senses they are not.** Theorem 1 also explains why: fatness on average follows from just
two facts, bounded degree and near-minimal typical distance (≤ (1+ε) log_{d−1} n).

Still open: (a) is there a bounded-degree expander family with average slimness O(1)? (b) is there one
with average four-point δ of order log n? For (a), the obvious candidate is the Li–Tucci family
(arXiv:1303.2952, §5: a tree "highway" plus an expander with stretched edges, Θ(n²) congestion).
There, typical geodesics follow the tree, so Theorem 1 does not apply. But a heuristic count shows
that the expander edges crossing the root split give shortcuts for a constant fraction (about 2^{−1.5c})
of pairs, and those shortcut geodesics make triangles Θ(log n)-fat. So that family is probably not
slim on average either. No proof either way.
Simulation (`../code/lt_slim.py`, evidence only, 120 random triangles per row). In this family with
stretch c = 4, the mean slimness grows like log n (5.5, 6.7, 8.1, 10.3 for n ≈ 1.3k, 5.4k, 21k, 86k).
With c = 8 it grows more slowly (5.1, 6.0, 6.8, 6.5 for n ≈ 2.6k to 168k); this is inconclusive at
these sizes.

## 3′. Every bounded-degree expander is hyperbolic on average (answers [GY24]'s third question)

**Theorem 3.** Let G be a connected graph on n vertices with maximum degree d and edge expansion
α: e(U, V∖U) ≥ α|U| whenever |U| ≤ n/2. Put β = α/d. Then E δ_fp(G) ≤ C(β), where C depends only on β.
In particular every family of bounded-degree expanders has bounded average (four-point) hyperbolicity.
This extends [GY24]'s random-regular result (o(ω(n)) for every ω → ∞) to all expanders.

*Proof.*
1. **Expansion.** For |U| ≤ n/2, both the outer and the inner vertex boundary of U have at least β|U|
   vertices. Hence for B_r = B(x, r): if |B_r| ≤ n/2 then |B_{r+1}| ≥ (1+β)|B_r|; and if |B_r| ≥ n/2 then
   |V∖B_{r+1}| ≤ (1−β)|V∖B_r|. (The inner boundary of V∖B_r is removed at each step.)
2. **Tails around f(x).** Let f(x) = min{r : |B(x,r)| ≥ n/4} and s0 = ⌈log_{1+β} 2⌉. Then
   |B(x, f(x) − k)| < (n/4)(1+β)^{−(k−1)} for k ≥ 1, and |V∖B(x, f(x) + s0 + k)| ≤ (n/2)(1−β)^k for
   k ≥ 0. So for uniform y, d(x,y) − f(x) has exponential tails on both sides, and
   E_y |d(x,y) − f(x)| ≤ C1(β) for every x.
3. **f is concentrated.** By symmetry of d, E_{x,y} |f(x) − f(y)| ≤ 2C1. Let K be a median of f. For each
   fixed y the median minimizes E_x|f(x) − c| over c, so E_x |f(x) − K| ≤ E_{x,y}|f(x) − f(y)| ≤ 2C1.
   Hence E_{x,y} |d(x,y) − K| ≤ 3C1.
4. **Four-point bound.** For any x, y, z, w with pair sums S1 ≥ S2 ≥ S3,
   δ_fp = (S1 − S2)/2 ≤ (|S1 − 2K| + |S2 − 2K|)/2 ≤ (1/2) Σ over the six pairs of |d − K|.
   Each pair of a uniform quadruple is a uniform pair, so E δ_fp ≤ (1/2)·6·3C1 = 9C1(β). ∎

**Explicit constant, checked in Lean** (`../lean/Expander.lean`, `expander_avgFp_le`): **E δ_fp(G) ≤ 9d/α.**
The formal proof replaces steps 1–2 by a telescoping sum. Let b_r = |B(x,r)| and let f be the first r with
2b_r ≥ n. For r < f, expansion of B(x,r) gives α b_r ≤ d(b_{r+1} − b_r). For r ≥ f, expansion of the complement
gives α(n − b_r) ≤ d(b_{r+1} − b_r). Summing over r, α Σ_y |d(x,y) − f| = α(Σ_{r<f} b_r + Σ_{r≥f} (n − b_r)) ≤ dn.
So C1 = d/α.

So for the average four-point notion, **all** bounded-degree expanders are hyperbolic on average. For
the slim and minsize notions, the standard families (random regular graphs and all Ramanujan graphs,
Corollary 3) are not: their triangles are (1/2 − o(1)) log_{d−1} n fat on average. Whether some
bounded-degree expander family has bounded average slimness remains open. arXiv:1501.07904 also asks the related question of δ-thin triangles a.a.s. in some expander family.

*Check (evidence, `../code/avg_fp.py`, 400 quadruples).*
- Random 3-regular: E δ_fp = 0.84, 0.94, 0.98 for n = 10³, 10⁴, 10⁵.
- Li–Tucci (c = 4): 1.30, 1.39, 1.44 for n ≈ 1.3k, 11k, 86k.
- Both are bounded, as the theorem predicts.

*Novelty.* [GY24] proves the random-regular case only. No general statement was found in a search
(Dec 2026). Yim's Yale dissertation on average hyperbolicity could not be accessed (HTTP 403) and was
not checked.

## 4. Tree fitting under bounded average slimness ([GY24]'s second question): the answer is no

[Gilbert and Yim, §6.2](https://arxiv.org/pdf/2412.05746#page=24) ask whether control of average slimness improves tree fitting. The benchmark is [Yim and Gilbert, Theorem 3.5](https://arxiv.org/pdf/2409.01010#page=6), with its proof in [§6.3](https://arxiv.org/pdf/2409.01010#page=17). The total unordered-pair error is at most 8 C(n−1,3) times their mean four-point defect over distinct quadruples. Theorem 3.4 concerns ultrametrics.

For n ≥ 4, repeated vertices in a quadruple contribute zero defect for a metric. Thus the mean over ordered quadruples with replacement equals 24 C(n,4) / n⁴ times their mean. The ordered mean pair error is twice the unordered total divided by n². Combining these normalizations gives an upper bound (8/3)n times the mean four-point defect in our convention. This comparison is a hand calculation. The lower bounds in Theorem 4 below use the marked-point convention.

**Lower bound (Lean: `FourPoint.lean`).** For every finite metric d and tree metric d_T on the same points,
E δ_fp(d) ≤ 3 · E|d − d_T|.
*Proof.* δ_fp(d_T) = 0, and δ_fp changes by at most half the total change of the six distances. Average. ∎

**Theorem 4** ([finite Lean proof](../lean/FiniteLadder.lean), `finite_obstruction`). For every N ≥ 1 there are n = 2N + 2 points in an unweighted graph
such that, for every choice of the geodesic sides, the average slimness is at most 24N/n³, while every tree metric
has average error at least 4N/n². So **every tree has average error ≥ (n/6) · (average slimness).**

*Construction.* Let h = N + 1. Take two paths l_0…l_h and r_0…r_h, the edge l_0r_0, and for 1 ≤ i ≤ h a path
l_i c_i r_i of length 2. Attach N leaves (set A) to r_0 and N leaves (set B) to l_0. The marked points are A, B, y = l_h
and y' = r_h. The Lean proof first studies an infinite ladder. A graph retraction onto this finite piece fixes every retained vertex, so distances agree and every shortest walk here maps to a shortest walk there.

*Proof.*
- *Slimness.* All geodesics between marked points are unique. Every triangle is a tripod (slimness 0), except those
  with corners a, y, y' with a ∈ A ∪ B. In these, l_i is within 2 of r_i, so the slimness is at most 2. There are
  6·2N such ordered triples.
- *Tree error.* For a ∈ A, b ∈ B the pair sums of a, b, y, y' are
  S_1 = d(a,b) + d(y,y') = 5, S_2 = d(a,y) + d(b,y') = 2h + 4, S_3 = d(a,y') + d(b,y) = 2h + 2. In a tree the largest sum is
  attained twice. So either S_2, S_3 change by at least 2 in total, or S_1, S_2 change by at least S_2 − S_1 = 2h − 1 in
  total. With G = 2h − 1 = 2N + 1 and e = |d − d_T| this gives
  G ≤ e(a,b) + e(y,y') + (G/2)[e(a,y) + e(b,y') + e(a,y') + e(b,y)].
  Sum over the N² pairs (a,b): the total error over unordered pairs is at least 2N. ∎

*Consequences.*
- **The factor n in the Yim–Gilbert bound cannot be improved, even in terms of average slimness.** Scaling the graph
  by n² gives average slimness at most 12 and average error at least n for every tree in the scaled units. [ScaledLadder](../lean/ScaledLadder.lean) proves these inequalities for all fits with zero four-point defect. For finite point sets in
  geodesic spaces the question is therefore settled: bounded average slimness gives nothing better, up to constants.
- **Conjecture E of the earlier draft (some tree has average error ≤ C · E δ_fp) is false.** A simpler
  counterexample is k cycles C_L glued at one vertex: a quadruple has δ_fp > 0 only if three of its points lie in one
  cycle, so E δ_fp = O(L/k²), but the lower bound applied inside each cycle gives average error Ω(L/k) for every
  tree (`../code/bouquet.py`, exact). The earlier numerical evidence came from families that do not have this shape.

**Theorem 5 (uniform average over all vertices of an unweighted graph; hand proof, not in Lean).** There are graphs
G_m on n = Θ(m⁵) vertices with E ζ_slim(G_m) = O(1) such that every tree metric has average error Ω(m) = Ω(n^{1/5}).

*Proof.* Let Δ = m² and H = m³. Take the ladder with sides of length H, bottom rung of length Δ and rungs of length 2Δ
at the heights Δ, 2Δ, …, H, all subdivided. Attach N = m⁵ leaves to each bottom corner (A, B) and M = m⁴ leaves to
each top corner (Y at l_H, Y' at r_H). The ladder has O(H) vertices.
- *Every triangle has slimness O(Δ).* Give each vertex its height (rung vertices have the height of the rung). A
  geodesic between heights t_1 ≤ t_2 passes every height in between and leaves [t_1, t_2] by at most O(Δ). Two vertices
  whose heights differ by s are at distance at most s + O(Δ). So a point on one side is within O(Δ) of the other
  two sides, which together connect the same corners.
- *Average slimness.* A triangle with all corners in A ∪ B ∪ Y ∪ Y' and at most one corner in Y ∪ Y' is a tripod up
  to O(1). So E ζ_slim ≤ O(1) + O(Δ) · [O(H/n) + O((M/n)²)] = O(1) + O(m²)·[O(m^{−2}) + O(m^{−2})] = O(1).
- *Tree error.* For a ∈ A, b ∈ B, y ∈ Y, y' ∈ Y' the inequality of Theorem 4 holds with G = 2H − Δ and gap 2Δ. Let ē be
  the average error over ordered pairs. Averaging over a, b, y, y' gives
  G ≤ ē n² [1/N² + 1/M² + (2G/Δ)/(NM)]. Here n²/N² = O(1), n²/M² = O(m²) and (G/Δ)·n²/(NM) = O(m²), so ē = Ω(H/m²) = Ω(m). ∎

*Simulation (`../code/ladder_whole_graph.py`, evidence only).* For m = 2, 3, 4, 5 the sampled average slimness is 1.1, 2.7, 3.5,
4.3 (the proof bounds it by a constant), and the certified lower bound on every tree's error is 0.04, 0.11, 0.20, 0.29.

*Not settled (a refinement, not the question asked):* the optimal exponent when the average runs over all vertices of
an unweighted graph. With other parameters the construction above gives a ratio error/slimness of order n^{1/3}; the
upper bound is O(n).
