# Q6 · Fat triangles throughout the fixed supercritical regime

[Overview](../README.md) · [Q6](../questions/Q6.md) · [Coverage](../VERIFICATION.md)

**Theorem.** Fix a real λ > 1. Sample each unordered pair independently with probability λ/n, and take a largest component with a fixed tie rule. Put L = log n / log λ. For every η > 0, with probability tending to one,

    mean minsize ≥ (1/2 − η)L,
    (1/2 − η)L ≤ mean slimness ≤ (1/2 + η)L.

The averages are over three independent uniform vertices of that component. The event works simultaneously for every choice of a shortest path for each ordered vertex pair. It also works after any finite randomization over such choices. In particular, one may select a path independently and uniformly for each ordered pair before drawing the triangle. Repetitions among its three ordered sides only arise when all three vertices agree.

[ERComplete.sparse](../lean/ERComplete.lean) proves the first assertion from λ > 1. [ERPaths.average](../lean/ERPaths.lean) proves existence of shortest-path systems and the finite averaging assertion. [ERLaw](../lean/ERLaw.lean) defines the finite product distribution. Clipping the probability to [0,1] for small n and assigning a dummy singleton at n = 0 do not affect the limit. Nothing here is uniform as λ decreases to 1.

## 1. Two probability estimates for adaptive searches

Write p = λ/n and take n sufficiently large. Let A be a set of potential edges determined by the sampled graph. Suppose flipping any bit in A leaves the entire set A unchanged. Write X for the number of present edges in A. For every real s,

    E [ exp(sX) / (1 + p(exp(s)−1))^|A| ] = 1.

Insert the normalized factor one bit at a time. Pair configurations differing only in that bit. Either the bit is ineligible in both, or it is eligible in both and all the other factors agree. The weighted two-point sum of its normalized factor is one. This proves the identity without assuming independence of the chosen set and the graph. Consequently, the probability that sX − |A|p(exp(s)−1) ≥ h is at most exp(−h). See [ERBits](../lean/ERBits.lean) and [ERTilt](../lean/ERTilt.lean).

For the second estimate, couple the graph with a thinner graph of density q < p by retaining each present edge independently with probability q/p. Suppose an event F forces absence of the bits in a set S. On F there must be a witness of at most m present edges such that retaining those edges preserves F, S and m under any thinning. Both S and m may depend on the graph. If everywhere on F

    m log(p/q) − |S|(p−q) ≤ h,

then Prₚ(F) ≤ exp(h). Indeed, conditional on the original graph the witness survives with probability at least (q/p)^m. Weight surviving configurations by (p/q)^m. In the reverse direction, conditional on the thinner graph, every absent edge stays absent in the original with probability (1−p)/(1−q) ≤ exp(−(p−q)), independently. The forced absences are recognizable from the thinner graph whenever the witness survives. Summing first in one order and then the other proves the bound. [ERCouple](../lean/ERCouple.lean) and [ERWitness.comparison](../lean/ERWitness.lean) prove this with finite sums.

## 2. Simultaneous upper bounds on spheres

For a root x use the reachable sphere Γᵣ and the closed ball Bᵣ. On a disconnected ambient graph, the reachability restriction matters. Mathlib's natural distance returns zero for unreachable vertices. The old conditional statement in the 614-proof archive omitted the restriction, which gave it an unintended, excessively strong radius-zero hypothesis. [ERFinal.from_counts](../lean/ERFinal.lean) now includes reachability. The direct proof below uses the actual breadth-first layers.

Let bᵣ = (r+1)² λʳ log n. At a first crossing from |Γᵣ| ≤ bᵣ to |Γᵣ₊₁| > bᵣ₊₁ take all potential edges from Γᵣ to the exterior of Bᵣ. Use the empty set when the first inequality fails. Flipping an eligible bit cannot change Bᵣ or its previous layers. There are at most nbᵣ trials and at least |Γᵣ₊₁| successes. Take z = r+1 and s = 2 log((z+1)/z). The inequality

    (z+1)²s − z²(exp(s)−1) ≥ 2

follows from (x+1) log x ≥ 2(x−1) for x ≥ 1. Thus the first estimate gives a probability at most exp(−2λ log n) for each root and crossing index. A union bound over n² choices gives failure at most n^(2−2λ). See [ERFrontier](../lean/ERFrontier.lean), [ERTrials](../lean/ERTrials.lean), [ERExponent](../lean/ERExponent.lean) and [ERGrowth.whp](../lean/ERGrowth.lean).

## 3. Lower growth and a linear component

Fix 1 < θ < ρ < λ. For sufficiently small α > 0 we have

    c = (1−α)(λ−ρ) − θ log(λ/ρ) > 0.

For any deterministic seed set and radius r let X and Y be its balls of radii r and r+1. The event

    |X| ≥ T,   |Y| ≤ αn,   |Y| ≤ θ|X|

has probability at most exp(−cT). Apply the second estimate with q = ρ/n. For each newly discovered vertex of Y retain one edge to the preceding layer. This forest of at most |Y| edges preserves all the layers through r+1, since thinning cannot shorten paths. At least |X|(n−|Y|) edges from X to the exterior of Y are forced absent. Substitution proves the claim. See [ERForest](../lean/ERForest.lean) and [ERExpansion.failure](../lean/ERExpansion.lean).

Apply the estimate to the first i vertices in a fixed order, for i from 1 to n, at radius n. These balls are unions of entire components. Let γ = min(1,α/2). If all components have size less than γn, the first union reaching γn has size at most 2γn and no further growth. The probability of this is at most n exp(−cγn). Hence a largest component has at least γn vertices with high probability. [ERClosure](../lean/ERClosure.lean) and [ERLarge.linear](../lean/ERLarge.lean) need neither a survival probability nor a uniqueness theorem.

## 4. Distances at two scales

For disjoint balls, the edges between their outermost layers form a set eligible for the first estimate. Use the empty set if the balls intersect. When the product of the layer sizes is at least 12n log n, the probability of disjoint balls and no such edge is at most n^(−6), using s = −1. Union over two roots and two radii below n costs at most n⁴. Thus with high probability every such pair of layers guarantees a root distance at most the sum of their radii plus one. See [ERWires](../lean/ERWires.lean) and [ERMeet.meeting](../lean/ERMeet.lean).

Choose z,t > 0 and 1/2 < a < 1 with a < (z−t) log θ. A root in a linear component reaches at least ⌈t log n⌉ vertices by radius ⌈t log n⌉. Except at a failure of the lower-growth estimate with T = t log n, its ball then grows by a factor greater than θ until it reaches n^a. This happens by radius ⌊z log n⌋ for large n. Some layer up to that radius has size at least n^a/(1+z log n), enough for two such roots to meet.

* For the diameter choose t so ct ≥ 2, then take z sufficiently large. A union bound over n roots and O(log n) radii succeeds. The diameter is O(log n).
* For typical distances take z = (1+ε/2)/(2 log λ). By choosing θ close to λ and t small we can still choose a > 1/2. For each root the failure probability is O(log n) n^(−ct), which tends to zero. Markov's inequality gives a vanishing fraction of exceptional roots. Since the component is linear in size, with high probability at most an ε fraction of its ordered pairs exceed (1+ε)L.

The parameter choices and rounding are checked in [ERScale](../lean/ERScale.lean) and [ERReady](../lean/ERReady.lean). See [ERTravel](../lean/ERTravel.lean), [ERSlowRoots](../lean/ERSlowRoots.lean), [ERCombine](../lean/ERCombine.lean) and [ERComplete](../lean/ERComplete.lean) for the two conclusions.

## 5. From distances to triangles

The deterministic colour-counting inequality in [FatTriangles](../lean/FatTriangles.lean) bounds the proportion of thin triangles. [TriangleMeans](../lean/TriangleMeans.lean) applies it after allowing for the three possible distant sides of a triangle. For threshold ⌊(1/2−ε)L⌋ the additional error is at most a constant times L⁹ exp(−ε log(λ)L/2), which vanishes. A triangle with all three sides at most (1+ε)L has slimness at most (1+ε)L/2 by using the nearer endpoint on each side. The logarithmic diameter controls the exceptional triples. [SphereDecay](../lean/SphereDecay.lean) and [GiantLimit](../lean/GiantLimit.lean) perform the limiting argument for arbitrarily small ε.

The [earlier discussion](hyperbolicity_note.md) gives a separate proof drawing on the literature. The direct Lean theorem uses none of those external random-graph theorems as hypotheses. This verification concerns the stated mathematics. Originality and publication priority have not been established.

## Small finite check

The [independent Python check](../code/check_er_exposure.py) uses all 1,024 labelled simple graphs on five vertices. The two adaptive edge sets survived 38,720 and 30,160 eligible single-bit flips. At p = 2/5 and exp(s) = 2 the tilted mass was exactly one at each of five radii. Across 158,720 choices of graph, nonempty seed set and radius, the script checked 2,376,300 thinnings that retain the chosen forest. Each preserved both required balls. See the [recorded output](../code/history/log_er_exposure.txt). These finite checks supplement the proof and are independent of the Lean files.
