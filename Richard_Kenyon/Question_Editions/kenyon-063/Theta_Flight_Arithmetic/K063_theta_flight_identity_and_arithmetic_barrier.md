# K063 new route: exact random-flight theta-graph overlap identity, and failure to isolate the fixed-tree rationality

This is an exact supporting calculation, not a complete answer to Kenyon–Winkler Q2. Source §8 Q2 in the 2009 published paper https://math.dartmouth.edu/~pw/papers/polymer.pdf explicitly asks for the individual equal-radius tree volumes and whether they are rational multiples of (2π)^(n−1). The unresolved minimal six-vertex moment I1 in ../Radius_Two_Realizability/K063_I1_rectangle_integral.md remains unresolved. The purpose here is to document a qualitatively different attempted approach (graphic inclusion-exclusion and flight convolution), which does not repeat angular mesh enclosures.

## 1. A direct distributional identity for a unit planar random flight

Let μ be uniform probability measure on the unit circle, S_l a sum of l independent μ steps, and B the unit disk. For l≥1 define p_l(x)=P(|x+S_(l−1)|<1)=(μ^(l−1)*1_B)(x); radial write p_l(r). Then for every r>0 at continuity points,

    p_l(r)= (1/l) P(|S_l|>r).                                  (1)

To prove it, as vector measures in R², ∇1_B=−2π x μ(dx). Conditional exchangeability of l unit steps given their sum gives

    μ^(l−1)*(x μ(dx)) = (x/l) μ^l(dx).

Indeed summing the same convolution measure over the l interchangeable steps yields the sum vector x times the l-step law. Thus ∇p_l=−(2π/l)x μ^l as distributions. Pair this identity against radial vector test fields (or integrate the radial derivative on annuli). With λ_l the law of |S_l|, one obtains the one-dimensional distribution identity −dp_l = λ_l/l on (0,∞). For l=1, this is the unit jump at1; for l≥2, λ_l has no point atom and p_l continuous on positive radii (μ*μ absolutely continuous in the plane, thereafter convolution preserves it). Since p_l vanishes for r>l, integrate to infinity to obtain (1). At l=2,r=0, literal strict p_2(0)=0 differs from the right limit1/2 because the single step is exactly unit distance; all integrals below use the right limit when needed. At l≥3, p_l(0)=1/l recovers Rayleigh–Spitzer's theorem (a classical result quoted and proved by polymer invariance in Kenyon–Winkler Corollary5). The positive-radius identity is stated here as a derivation, without asserting novelty.

## 2. Generalized theta graph: exact reduction of spanning-tree overlap integrals to one-dimensional radial laws

Take a graph A with two terminals connected by k≥2 internally vertex-disjoint paths, of lengths l_1,…,l_k≥2 (allowing length1 for at most one path with Stieltjes endpoint care). A spanning tree T preserves exactly one complete path, say path i, and deletes exactly one edge on each other path. Root at a terminal. Sample independent normalized absolute angles along T. For each deleted edge, the displacement is ±S_(l_i) plus the random flight of the remaining l_j−1 edges in that broken path; the signs do not affect their independent uniform laws. Conditional on terminal displacement x=S_(l_i), the k−1 broken-path random flights are independent, because their edge sets are disjoint. Thus the probability I_A(T) that every omitted edge of A has endpoint separation <1 (the overlap-all inclusion-exclusion coefficient) is exactly

    J_i = ∫ [∏_{j≠i} p_(l_j)(r)] λ_(l_i)(dr).                 (2)

It depends on the length of the retained complete path, not the positions of the deleted edges. There are ∏_{j≠i} l_j spanning trees of that type. By (1) and continuity for lengths≥2,

    Σ_i (∏_{j≠i} l_j) J_i
      = −(∏_j l_j) ∫ d(∏_j p_(l_j)(r)) = 1.                 (3)

This also follows from the characteristic-polynomial G-polymer volume identity by coefficient extraction, as below. In the equal-length case all J_i equal, and (3) evaluates each exactly rationally: J_i=1/(k l^(k−1)). For mixed lengths it gives one relation but does not evaluate individual cross-radial moments.

For the smallest mixed theta suitable for six vertices, lengths (2,2,3), write J_3=∫p_2² dλ_3 and J_2=∫p_2 p_3 dλ_2. Then J_2=1/12−J_3/3 by integration by parts (p_2=arccos(r/2)/π on [0,2], p_3(0)=1/3 and −p_3′=λ_3/3), so 4J_3+12J_2=1 is tautologically the same terminal identity. One cannot infer the arithmetic of either cross integral from the total. In particular, no unsupported evaluation of a three-step radial law (elliptic in general) is used.

## 3. General graph invariance coefficient extraction, and why it does not isolate a fixed equal-radius tree

For any connected graph G on n labeled vertices, classical Kenyon–Winkler Theorem4 gives normalized G-polymer volume |T_G(1,0)|, equivalently (−1)^(n−1) times the connected-subgraph coefficient of its chromatic polynomial. For a fixed tree T⊂G and an iid angular assignment, let O_e be the indicator that endpoints of a non-tree edge e overlap (<1). V_G(T)=E ∏_{e∈G\T}(1−O_e). Now choose G randomly by independent inclusion of all potential edges e with probabilities p_e∈[0,1], and define volume zero for disconnected G. Averaging the exact G-polymer theorem yields the multiaffine identity

    Σ_T (∏_{e∈T}p_e) E[∏_{e∉T}(1−p_e O_e)]
      = Σ_{A connected spanning} (−1)^(|A|−n+1) ∏_{e∈A}p_e.

(Use the standard spanning-subgraph chromatic polynomial formula.) Comparing the coefficient of a fixed connected spanning A gives

    Σ_{T spanning tree of A} I_A(T)=1,
    I_A(T)=E ∏_{e∈A\T} O_e.                                 (4)

All fixed-tree equal-disk nonoverlap volumes are consequently finite alternating sums V_Kn(T)=Σ_{A⊃T} (−1)^(|A|−n+1) I_A(T). Formula (4) sums over spanning trees at fixed edge-set A; it does not isolate the specific I_A(T), and cannot on its own prove rationality. The theta example gives an explicit illustration where the independent-looking flight derivative relations yield exactly the same total rather than the needed individual arithmetic.

**Remaining barrier:** To finish Q2 one must prove a specific normalized volume irrational or rationality/evaluation for arbitrary T. The six-vertex B volume is equivalent to the nonlinear angular moment I1 already recorded previously. Neither (1)–(4) nor graph symmetry supplies a new independent relation fixing that moment. K064 Q3 asks the expected large-size graph/geometric diameters, after the 3D sqrt theorem; none of these finite-flight identities gives those exponents. No complete closure, numerical irrationality inference, end-to-end Lean claim, or publication action.
