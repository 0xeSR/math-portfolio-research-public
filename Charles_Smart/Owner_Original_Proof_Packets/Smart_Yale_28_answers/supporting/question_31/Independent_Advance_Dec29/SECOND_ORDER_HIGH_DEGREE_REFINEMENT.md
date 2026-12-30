# High-degree resonance windows: a second-order large-disorder refinement

December 29, 2026. Independent supplement to *Order-inverse-disorder resonance windows in the planar Anderson–Bernoulli model*. This is partial progress, not the full Ding–Smart Problem 1.2. The results below rely on Li, arXiv:2002.11580, §§2–4, with the source changes checked explicitly. No full analytic Lean replay or historical priority assertion is made.

## Statement

Use the notation of the companion large-disorder proof, with Bernoulli values 0,V, E_r the finite set of Dirichlet eigenvalues of the free nearest-neighbor lattice Laplacian on connected subsets of one r-bit, and r an odd integer of order K log log V. Let ε₀ be the numerical frame-width parameter of Li Definition 2.3. Define

D_r = (ceil(ε₀r/30)+2)^2,
σ_r = 8^(−r^4).

Call e ∈ E_r high-degree when its algebraic degree over Q exceeds D_r. For a high-degree e, define the finite set C_r(e) as follows. For every subset S of Q_r and every binary assignment of low/high sites in S, write L_S for the free Dirichlet Laplacian on its low sites, B_S for the low-to-high hopping block (entries −1 on neighboring sites, 0 otherwise), and P_S for the orthogonal projection onto ker(L_S−eI). If P_S≠0, include the eigenvalues of P_S B_S B_S^* P_S acting on ran P_S in C_r(e). Each member a of C_r(e) is in [0,16], and |C_r(e)|≤r²3^(r²).

There are numerical constants A,C,K,V₀>0 such that for V≥V₀, planar Anderson–Bernoulli localization holds almost surely throughout the lower band except the following intervals (and with the corresponding reflected intervals in the upper band):

* For low-degree e: [e−A/V,e+A/V], exactly as previously.
* For high-degree e: the union, over a∈C_r(e), of [e−a/V−C/(V²σ_r),e−a/V+C/(V²σ_r)].

Only the high-degree exclusions are improved. Their total Lebesgue length is V^(−2+o(1)), not merely V^(−1+o(1)). There are high-degree centers for all sufficiently large r. The low-degree windows, in particular around e=4, are not removed.

## 1. Separation of free energy centers

Each e∈E_r is an algebraic integer, a root of a monic characteristic polynomial of degree≤r² of a symmetric integer matrix with all eigenvalues in [0,8]. Every algebraic conjugate of e therefore belongs to [0,8]. For distinct e,f, their nonzero algebraic-integer difference belongs to Q(e,f) of degree ≤r^4. Its field norm is a nonzero integer; all its conjugates have absolute value ≤8. Thus |e−f|≥8^(1−r^4)≥σ_r. As r=O(loglog V), Vσ_r→∞ and indeed σ_r=V^(−o(1)). Consequently the windows of radius A/V centered at distinct free energies are disjoint for large V.

The set of selected centers is nonempty. Choose distinct odd primes p between approximately r/4 and r/2 and q between approximately r/2 and r, using Bertrand's theorem. The rectangle (p−1)×(q−1) fits the bit. Its free eigenvalue e=4−2cos(2π/p)−2cos(2π/q) has degree (p−1)(q−1)/4. The real prime-cyclotomic fields are Galois and linearly disjoint because their full cyclotomic fields have coprime conductors. A coincidence of two conjugate sums would put the difference of two conjugates from either field in Q; iterating the finite-order automorphism relating those conjugates shows that rational difference is zero. Hence all product-many sums are distinct. This degree is bounded below by a numerical constant times r² (e.g. r²/64 for large r) and exceeds D_r, since ε₀ is small.

## 2. Strengthened admissibility and buffered cuts

Strengthen Li Definition 2.4 by forbidding **any** low path contained in a frame F_r(b) whose endpoints differ by at least ε₀r/30 in the lattice maximum norm, in addition to the original two conditions. This is frame-measurable. Li Proposition 2.2 bounds the failure probability of the new condition by r² exp(−c₀ ε₀r/60), after harmless rounding; the same union bound as Proposition 2.6 therefore gives failure probability exp(−8c₁' r) for a smaller positive numerical c₁'. Perfect boxes now mean all contained bits satisfy this stronger condition. Proposition 2.19 holds with c₁' in place of c₁.

As in the companion proof, every low component of a perfect r-dyadic box lies in a single contained r-bit, even under arbitrary independent assignments of potentials in the unfrozen interiors. See Li Lemma 2.15 and proof of Proposition 2.21: choose a covering bit whose complement within the large box is at distance ≥ε₀r/7 from a chosen vertex in the component. A path leaving that bit would contain a backward frame path from the inner outer-box boundary to distance ε₀r/30, forbidden by original admissibility. If a low component does not meet any interior Ω_r, it lies in the frame of that covering bit and the stronger condition gives diameter <ε₀r/30. Thus its size is at most D_r. Its Dirichlet operator has a characteristic polynomial of degree ≤D_r, so it cannot have a high-degree eigenvalue e.

Every component that does meet Ω_r(b) lies in S_r(b), defined in Li Definition 2.7: take its low paths from Ω, and use the definition of the maximal connected set in Ω union the low frame sites. Lemma 2.8 places S_r(b) strictly inside Ω̃_r(b), and all its outside boundary sites are high. Hence every e-resonant component (one with e in its free spectrum) lies in one core S_r(b). Such cores are disjoint and separated sufficiently that the one-edge neighborhoods do not intersect neighboring bits, by Remark 2.5(1).

Replace S_r(b) throughout the cutting procedure by Ŝ_r(b)=S_r(b)∪∂⁺S_r(b), adding one high layer. This is still frame-measurable, contains Ω_r, is connected, and lies in Ω̃_r by Lemma 2.8(1). All inside boundary endpoints of Ŝ are high, since all nearest neighbors of every vertex of S_r were included. Thus no modified edge joins two low sites. More importantly no cut modifies a low-to-high entry incident to an e-resonant low site: both it and every high neighbor lie inside its Ŝ core. If another bit is cut, separation of the cores prevents any such edge overlap. The cut endpoints belong to the one-neighbor enlargement of Ω̃_r, disjoint from every other r-bit by Remark 2.5(1). This last fact is also sufficient for the defect avoidance in Li Claim 3.21.

## 3. Second-order initialized weighted resolvent

Fix a perfect box and any permitted buffered cut set and t∈[0,1]. Fix a high-degree e and |E−e|≤A/V. On the low sites form zero-cost equivalence classes by taking every low connected component and merging all e-resonant components lying in the same core. Every resulting class has spatial diameter≤r. Add zero-cost links within classes and use cost one for ordinary nearest-neighbor edges between classes and elsewhere; the resulting pseudometric d* satisfies |x−y|≤(r+1)(d*(x,y)+1). Conjugation by the diagonal weight exp(d*(x,y)) for fixed y has ratios in [e^−1,e] on physical neighboring sites, and weight constant on each low component and each merged resonant class. Here exp(1), not the energy e, is meant in the ratio bounds.

Write the weighted matrix at energy E in low/high blocks as [[L₀−E,B],[C,D]]. Then L₀ is the direct sum of the original free Dirichlet operators on the low components, unchanged by the weighting or cuts. Both cross operators have norm≤4 exp(1) by row/column sum bounds. The weighted high block is VI+D₀ with ||D₀||≤4+4 exp(1) for E∈[0,8]. Its inverse is V⁻¹I+R_D, ||R_D||≤2(4+4 exp(1))/V² for sufficiently large V. Therefore the first Schur complement is

S_w=L₀−EI−V⁻¹BC+R,  ||R||≤C₀/V²,

for a numerical C₀. Let P project onto ker(L₀−eI) and Q=I−P. The weight is scalar on each low component, thus commutes with P and Q. Moreover PBCP equals A=P B_unweighted B_unweighted^* P and is independent of cuts and weights. Indeed all resonant low-to-high entries are untouched by the buffered cuts; products between different cores vanish because no two resonant low vertices from different cores share a high neighbor; on each core the low weights are equal. Consequently A is the direct sum of the core matrices acting on their resonant eigenspaces. Every eigenvalue of A belongs to C_r(e): the same core and its low/high assignment, restricted to Ŝ within Q_r, realizes the resonant projection and all relevant high neighbors. Any additional low component inside Ŝ lies in that core or is a frame-only component, so no extraneous resonant mode in the latter case.

On Q the distance of spec(L₀|Q) to E is at least σ_r−A/V≥σ_r/2. The norm of the first Schur perturbation is at most C₁/V. Thus Q S_w Q is invertible there with norm of inverse ≤4/σ_r for large V. The offdiagonal blocks P S_w Q and Q S_w P have norms≤C₁/V, since L₀ preserves both eigenspaces. A second Schur complement gives from the exact block factorization

F_w=(e−E)I−A/V+R_*,   ||R_*||≤C₂/(V²σ_r).

The constants are numerical and independent of size of the perfect box and of t or interior assignments. If P=0, the first complementary inverse already supplies the bound. Otherwise, outside the selected intervals of radius C/(V²σ_r) with C≥4C₂, the inverse of the unperturbed self-adjoint part of F_w has norm ≤V²σ_r/C. Neumann inversion gives ||F_w⁻¹||≤2V²σ_r/C. The triangular factors of this second Schur inversion are bounded by 1+O((Vσ_r)⁻¹), so ||S_w⁻¹||≤O(max{V²σ_r,σ_r⁻¹})=O(V²σ_r), using Vσ_r→∞. The first Schur inversion has triangular factors 1+O(1/V). After undoing the weighting, for all large V,

|G_Q^{R,t}(x,y;E)|≤ V³ exp(−|x−y|/(r+1)).

This proves the improved initial resolvent estimate and does not assume existence of an inverse beforehand. Empty low, high or complementary spaces use the corresponding direct-block bounds.

The identical unweighted argument works on **any** S⊂Q_r, without perfectness: all low components fit the bit, all possible first-order A matrices are included in C_r(e) by definition, and no cuts are needed. The spectral gap at E is ≥c/(V²σ_r) (or larger if P=0) by the unweighted inverse estimate. In particular the gap exceeds V^-3 for sufficiently large V.

For E outside all original A/V windows use the previous weighted-collapse estimate, valid also for the buffered cuts because no low-low edge is changed. For E within a low-degree window we still make no assertion. This establishes both the perfect-box bound and isolated small-domain spectral avoidance at every claimed E.

## 4. Verification of the changed source dependencies

In Li Sections 3–4 replace admissibility with the stronger event, S_r with Ŝ_r, and J_r^V with the new set of exceptions. The only uses changed in the proof of Proposition 3.18 are as follows.

* Equation (3.17): at t=1 the operator is the direct sum of H_{Ŝ_r(b)} and the remaining operator; the latter depends only on frozen potential because Ω_r(b)⊂Ŝ_r(b), and Ŝ is frame-determined and disjoint from other bits.
* Equation (3.18): the isolated blocks have no eigenvalues within V^-R₄ of E by the unweighted bound of §3 (and the previous A/(8V) estimate off old windows). R₄ tends to infinity with r, in particular R₄≥3. The new unweighted bound just given is strictly stronger than needed.
* Claim 3.21 and equations (3.19)–(3.20): the set of affected edges is now ∪∂Ŝ_r(b). Every endpoint is in the one-neighbor neighborhood of Ω̃_r(b); by Remark 2.5 and Lemma 2.15 this avoids every defect box, which is a union of other r-bits. The number of edges is still at most the number of edges of Q, so the same eigenfunction perturbation bound follows from assumption (10). The source did not require the specific potential value at cut endpoints here.
* Claim 3.23 crossing/noncrossing graph: replace the isolated S_r matrix by Ŝ_r. The unfrozen Ω assignment is still the only data varied, all others frame-fixed, rank-one interlacing and index changes identical, and the graph degree still ≤2r². Claims 3.19, 3.20, 3.22, 3.24 and all unique-continuation and Sperner arguments then follow unchanged. Stronger admissibility requires no additional frozen information.

In Theorem 4.7 choose L₁ as before with the decreased c₁', and γ₁=1/((r+1)log V). Initial perfect-box estimate V³ V^(−γ₁ distance) is compatible with Definition 4.6 because L₁^(1−ε)>3. The previous parameter choice r~KloglogV with c₁' δ²K/2>1 gives all γ_k≥γ₁/2≫L_j^-δ. The same explicit replacements in Claim 4.10 (good-box eigenfunction bound using Lemma 4.5) and Claim 4.12 (Lemma 4.2 permits m≥2R₅^-δ) work. All later geometry, frozen-set construction, and probability estimates are unchanged: the new block remains contained in Ω̃_r and strong admissibility is still frame-measurable. The fixed-V standard multiscale-to-localization transfer invoked by Li applies with a positive uniform-in-scale rate. Energy reflection gives the upper band.

## 5. Size and remaining obstruction

There are at most r²2^(r²) distinct free energy centers and at most r²3^(r²) first-order shifts per selected center from the ternary choice absent/low/high at each bit site. The total interval length for high-degree centers, counting both bands, is at most

4C r^4 6^(r²) 8^(r^4)/V² = V^(−2+o(1)).

The proof does not improve the low-degree windows or establish all-disorder localization. At e=4, failure of a purely deterministic all-perfect-box approach is exact: on an odd square choose potential 0 precisely at positions with both coordinates odd (relative to one-based coordinates), high elsewhere. All low sites are isolated, so all frame admissibility conditions, including the stronger one, hold. The nonzero Dirichlet vector φ(x,y)=sin(πx/2)sin(πy/2) has Wφ=0 and adjacency Aφ=0: every adjacent pair with nonzero contributions on a coordinate axis cancels. Thus Hφ=4φ for every V. The effective resonant matrix has a zero eigenvalue as well. A new probabilistic initial event treating low-degree resonant clusters, not merely strengthened uniform deterministic resolvent bounds, is needed. The deterministic example is not a counterexample for IID Anderson localization.

AI-assisted mathematical investigation and independent mathematical checks contributed to this technical note. It is not a complete proof of Ding–Smart Problem 1.2 and has no end-to-end Lean replay.

## Addendum: one-sided narrowing for every free energy, including low degree

For every fixed B>0 the low-degree exception intervals can additionally be replaced by [e−A/V,e+1/(V(log V)^B)], without changing the high-degree second-order assertion. This uses the sign, rather than only the norm, of the high-site elimination.

Let E=e+η in the lower band, 0<η≤A/V, and consider the unweighted first Schur complement S=L₀−EI−B₀D₀⁻¹B₀* on low sites for any permitted cut. Here D₀=V I+(4−E)I−A_high is positive definite and ||D₀⁻¹||≤1/(V−8). Consequently 0≤B₀D₀⁻¹B₀*≤16/(V−8) I. For each eigenvalue μ_j of L₀, the correspondingly ordered eigenvalue of S is at most μ_j−E and at least μ_j−E−16/(V−8), by the finite-dimensional min–max principle. If μ_j≤e the first bound is ≤−η. If μ_j>e the second bound is ≥σ_r−η−16/(V−8)≥σ_r/2. Thus ||S⁻¹||≤1/η; the same argument applies for every subset of a bit without admissibility assumptions.

Use the earlier collapse of each ordinary low component (no resonant merging) and weight exp(θ d*) for 0<θ≤1. Weighted cross blocks differ from their unweighted versions by norm at most 4(exp(θ)−1)≤4e θ, using row and column sums. The high block differs by the same bound, so its inverse differs by O(θ/V²) by the resolvent identity. Combining the three factors of the Schur correction, ||S_w−S||≤C θ/V for a numerical C. If η≥1/(V(log V)^B), choose θ=c/(log V)^B with c>0 sufficiently small. Neumann inversion gives ||S_w⁻¹||≤2/η, with the remaining block inversion factors 1+O(1/V). Thus |G(x,y)|≤V² exp(−θ|x−y|/(r+1)) for large V. On arbitrary isolated subsets of a bit the unweighted gap is at least a fixed multiple of η, which exceeds V^−R₄ in Proposition 3.18.

For the entire combined localization result choose γ₁=θ/((r+1)log V). Increase K in r~Kloglog V so c₁'δ²K/2>B+1; then γ₁≫L₁^−δ and the same proof of Claims 4.10–4.12 applies. In Lemma 4.5, β=γ log V is now at least c/(2(r+1)(log V)^B), still overwhelming the required exponentially tiny energy perturbation. The high-degree and off-window initialized bounds are stronger, so the common decay choice works for all asserted energies. All low-degree upper half-windows except the indicated thin interval are therefore removed. The low-degree centers themselves, and the lower resonance bands, remain unresolved by this argument.
