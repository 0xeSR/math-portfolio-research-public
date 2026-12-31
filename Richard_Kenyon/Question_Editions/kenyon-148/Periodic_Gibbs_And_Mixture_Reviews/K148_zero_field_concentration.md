# K148: independent completion of the periodic zero-field winding concentration and scalar-mixture reduction

**Scope.** Primary source Kenyon–Prause, *The genus-zero five-vertex model*, arXiv:2101.04195v3 §§2.1–2.2, asks about uniqueness/equivalence of fixed-slope and field ensembles, and the actual mixture at corners of the pressure. This note independently checks and supplies details for K148 Theorem 12 and §31, combined with the earlier rigorous laminate note `recovery_1802/phase/K148_laminate.md`. It applies to all fixed positive periodic lists in the small-weight regime, at zero magnetic field. It proves exponential exclusion of torus windings separated from the curved coexistence boundary and identifies the exact scalar finite matrix sequence governing every local subsequential mixture. It does **not** prove convergence of that scalar sequence or identify its asymptotic measures for arbitrary lists, nor assert proof of liquid-phase uniqueness or all original questions. Thus K148 remains partial.

## 1. Notation and previously reviewed entropy inputs

Use geometrically north/west paths and a period-compatible square torus of side N. Let A_i and B_j be positive periodic squared factors with p_{ij}=A_i B_j<1. At an empty vertex the physical weight is 1-p, at a straight vertex it is 1, at either turn it is sqrt(p). Define

    S(z)=av_i zA_i/(1+zA_i),  T(z)=av_j B_j/(z+B_j), z in [0,infinity].

The curve Γ=(S(z),T(z)) is a strictly convex decreasing graph, joining (0,1) to (1,0), and K=conv Γ lies between that graph and the top of the slope triangle. Write μ_z for the stationary product-cut Gibbs law with those mean slopes. These laws are continuous in z, including endpoints. The exact two-bit stochastic rule in diagonal time is 00→11 with probability p or 00→00 with probability 1-p; 11→00 with probability one; 10 and 01 are unchanged. Its square-root product with the reverse local rule equals the physical weight. The forward/reverse conditional-entropy identity and weighted exchangeability reviewed in the earlier note imply every period-stationary law has score h+E log w ≤0, and equality iff it is a mixture of the μ_z. Each μ_z is period-ergodic. The strict convexity of Γ makes each point of Γ extreme in K. The earlier laminate proof supplies exp(-o(N²)) lower partition weights at all legal fixed-winding sequences converging to interior slopes in K, and at all legal box boundary sequences uniformly approaching their affine profiles. In particular at Γ interior both the local fixed-winding limit and the ergodic Gibbs law are μ_z, by entropy and extremality. At endpoints (0,1),(1,0) local convergence follows immediately from vanishing defect density. We use precisely these already reviewed facts, not Theorems 13–21 or the liquid contour chain.

## 2. Exact Bernoulli representation and finite solution multiplicity

Identify a legal integer height h on the universal cover of the torus, up to an additive constant, with its physical gradient configuration. Its periods are (k,l); its scaled slope is c=(k/N,l/N) (interchange coordinate names if needed). Heights have nonnegative axis increments and northeast increment at most one. Sample independent coins ξ_{ij}∈{0,1} with probabilities p_{ij}. Impose the exact max-plus equation on each face receiving the southwest, south and west predecessor faces,

    h_NE=max(h_NW,h_SE,h_SW+ξ_{ij}).

Given the two incoming legal bits, this is exactly the above stochastic transition. The ratio between the stochastic probability of the prescribed transition and the physical vertex weight is p^{(n_out−n_in)/2}=p^{(w_out−w_in)/2}, where the two differences are equal (the W bit uses the reversed west direction). In the product on the torus use A_i to pair north-bit differences in each column and B_j to pair W-bit differences in each row; both sums telescope to zero. Thus for every legal configuration the probability that it solves these equations is exactly its original physical weight. Summing over configurations proves Z_{k,l}=E X, where X counts legal integer solutions up to constants.

For a given coin realization form the directed finite torus graph on faces with edges from each predecessor into its northeast vertex, of rewards 0,0 or ξ_{ij}. Correct every reward by subtracting the corresponding increment of the affine plane of slope c. Then the periodic remainder of a solution is a potential whose value-step dominates every corrected edge reward and at least one incoming edge at each face is tight. Existence of a solution implies every directed cycle has nonpositive corrected reward. Every zero-sum cycle is tight in every solution. Let J count the strongly connected components of the directed graph of zero-cycle edges that contain cycles (it need not count acyclic components). Then J≥1 whenever there is a solution, since following tight predecessors backwards on the finite graph must reach a cycle, whose edge weights telescope to zero.

For each such component choose one vertex. Values of the periodic remainder on these representatives determine every solution up to an additive constant: values within one zero-cycle SCC are forced by tight edge paths. If two candidate solutions agree there, consider their periodic difference. A strictly positive maximum of the difference propagates along any tight predecessor of the first solution: for a tight edge u→v for h1 and an inequality for h2, (h1−h2)(v)≤(h1−h2)(u). Iteration reaches a zero-sum cycle, where the difference is zero, a contradiction. Swap the two solutions for the opposite inequality. Pin the height at the first representative. In a fixed fundamental square all relative heights lie in an interval of length at most 4N by the global directed Lipschitz bounds and the period offsets. Each remaining representative therefore has at most 4N+1 possible integer values (its fixed plane offset does not change this count). Consequently

    X ≤ (4N+1)^(J−1) whenever X>0.

No probabilistic independence of components is assumed.

## 3. Stationary-cut exponential path upper bound

Fix z∈(0,infty) and a deterministic δ>0. A directed path with steps (1,0),(0,1),(1,1), rewards 0,0,ξ on those steps, contained in a rectangle from a starting face to a terminal displaced by (i,j), is dominated by the stationary-product-cut height difference over that rectangle. For justification initialize bottom and left boundary increments independently with odds zA and B/z in their respective label coordinates, and use the same independent interior ξ. The finite two-bit balance ensures the product law on every down-right frontier. The stationary height dominates every directed path reward by the recursion. The difference of heights between start and terminal equals the sum of bottom horizontal and right vertical increments (or the other coordinate pair under the coordinate convention). Each segment individually consists of independent Bernoulli bits of the correct respective odds. Their two sums need not be mutually independent. Their mean totals equal iS(z)+jT(z)+O(1), with O(1) uniform over phases, because the periods are finite. For i+j sufficiently large, Hoeffding and union over the two segment deviations show

    P{there exists a directed path with reward ≥ iS(z)+jT(z)+δ(i+j)}
       ≤ C exp(-c(i+j)).

This estimate concerns the ordinary independent Bernoulli field, by the coupling; it covers zero width or height (the nonzero segment alone). Constants can be chosen uniformly over starting residues and z in a fixed compact subset of (0,infty). More generally fixed finitely many z values and positive δ values suffice below.

## 4. Sector suppression above Γ at speed N

Suppose the slope c=(k/N,l/N) satisfies

    c_1≥S(z)+δ, c_2≥T(z)+δ

for some z,δ as in §3. For any simple zero-sum cycle in a solution, its lift to the universal cover has nonnegative coordinate displacement, a nonzero vector in N Z² (each step is northeast or one positive axis step). Thus its length is at least N. Its total uncorrected reward is exactly its slope c dotted with its displacement. Partition the cycle into consecutive segments of step lengths between N/8 and N/3 (use floor/ceil adjusted bounds; choose equal segment lengths approximately N/4, so all stated bounds hold for large N). At least one segment has reward ≥ c dotted with its displacement, since this holds in total. Its displacement (i,j) therefore satisfies the §3 exceptional-event threshold. Moreover i,j≤N/3, its rectangle projects injectively to the torus, including its diagonal arrival coin sites, and i+j≥N/8. Let E_N be the increasing event in the finite product torus coin field that some segment in one of these rectangles is exceptional. There are O(N⁴) possible starting locations and displacements, so §3 gives P(E_N)≤exp(-c_0 N) for large N.

Distinct critical SCCs in a solvable realization each contain such a simple cycle, and their cycles are vertex-disjoint. Choosing one exceptional segment per cycle gives disjoint witnesses of E_N: indeed a witnessing chain uses only the coordinates of successful diagonal steps, which are identified by their arrival vertices; no failed coins are required for an increasing event. By the BK inequality for increasing events of a finite independent product (inhomogeneous Bernoulli probabilities allowed), the probability of at least j pairwise disjoint occurrences of E_N is at most P(E_N)^j. Thus

    Z_{k,l}=E X
      ≤ sum_{j≥1} (4N+1)^(j−1) exp(-j c_0 N)
      ≤ 2 exp(-c_0 N).

The constants can be chosen uniformly over every slope set satisfying the displayed coordinate gap, and finitely many such sets. This step does not rely on any unknown speed-N partition asymptotic, Bethe formula, or liquid theorem.

## 5. Unrestricted zero-field torus and empirical law

Fix ε>0. Every v∈K separated by ε from Γ strictly dominates some Γ interior point in both coordinates. Indeed the strictly decreasing continuous graph has t strictly above its graph value; for s∈(0,1) first choose a slightly smaller s' whose graph value is still below t, then use its interior parameter z. The endpoints do not occur in the separated set. Compactness gives a neighborhood of the separated part of K covered by finitely many such strict-dominance tests with positive common gap δ. Consequently the §4 bound holds for every winding near that part, including top-side interior slopes.

The remaining separated slopes stay a positive distance from K. Their sector partition weights are uniformly exponentially small at area speed N². To check, if not choose sectors with normalized logarithm tending to a nonnegative value, restricted Gibbs distributions, and translation-averaged local subsequences. The entropy block upper bound in the reviewed laminate note gives a stationary limit with score≥0. The mean slope of that limit is the limiting winding (local gradient average), which is separated from K. Score nonnegativity forces zero score and hence mean in K by §1, contradiction. Compactness of the limiting slope set makes the bound uniform.

There are at most (N+1)² possible windings. The full zero-field torus normalizer is at least one, since the all-north state of weight one is legal. The previous uniform estimates therefore prove

    P_{zero field}{dist((k/N,l/N), Γ)> ε} ≤ exp(-c_ε N)

for all sufficiently large period-compatible N.

For any deterministic slope sequence approaching a point of Γ, §1 gives convergence of the **local** torus law to μ_z. It also gives convergence of its **empirical translated law** in probability to μ_z. Indeed any distributional subsequential limit of the random empirical measures is supported on stationary measures, by the period torus averaging; its barycenter is the local limiting law. Ergodicity of μ_z is extremality among stationary measures, forcing this decomposition to concentrate on μ_z. This applies at endpoints too via local defect bounds. Continuity of μ_z and compactness of Γ now make this convergence uniform for sequences whose distance to Γ tends to zero; a failure would select a subsequence of sectors approaching some Γ point and contradict the deterministic sequence result. Combining with winding concentration, let `M_N` be the empirical translated law under unrestricted zero field and `z_N=S^{-1}(k/N)` (extended at 0,1). Then

    dist_weak(M_N, μ_{z_N}) → 0  in probability.

Hence for any fixed local test, its expectation differs by o(1) from E[μ_{z_N}(test)]. This proves the claimed uniform probabilistic reduction.

## 6. Exact scalar finite-matrix prescription with all periodic phases

Here the first winding m is the number of vertical crossings of each horizontal row interface, so s=m/N and z_N=S^{-1}(s), in the convention of K148. For 0<m<N, write the incoming cyclic set of columns as x_i, with lift x_{i+m}=x_i+N. The outgoing set consists uniquely (when legal) of one point y_i with x_{i-1}<y_i≤x_i. Indeed each north-entering path either continues straight or travels west to its north-exit column; it cannot cross the preceding north-arrival pole. These open-closed intervals partition the circle, so an allowed outgoing set determines the choices. The exact row-j weight for this pair of sets is a product over i of

    [(A_{x_i} A_{y_i})^{1/2} B_j]^{1_{y_i<x_i}}
        * product_{x_{i-1}<h<y_i} (1-A_h B_j),

because a nonzero west segment has exactly two turns, intermediate cells are west straights, and all unused cells on its left in the gap are empty. For zero west segment the sole occupied cell is a north straight and all earlier gap cells are empty. Define R_j(m) by these products and zero for impossible pairs. Row order and cyclic trace count precisely the full periodic histories, with all second windings summed. In particular

    W_m = trace(R_1(m)...R_N(m))   (0<m<N),
    W_0 = product_{j=1}^N [1+product_{i=1}^N(1-A_i B_j)],
    W_N=1.

For no north arrivals a row is either entirely west-occupied or empty, independently. Full occupation by north directions forces all north straights. Therefore P(s=m/N)=W_m/(sum_m W_m) exactly, with no asymptotic or normalization ambiguity. The unrestricted zero-field local law thus differs by o(1) on every cylinder from

    sum_{m=0}^N W_m μ_{S^{-1}(m/N)} / sum_{m=0}^N W_m.

This is a complete **scalar reduction** valid for every fixed periodic parameter array. The set of local subsequential laws is exactly the image under the mixture map of the set of weak subsequential limits of the explicitly computable measures `sum_m W_m δ_{m/N}/sum_m W_m`. The image is injective: under μ_z, period-averaged north density converges almost surely to S(z) by ergodicity, and in a mixture the law of that measurable density recovers the mixing probability on [0,1]. This is qualitative plus exact finite computation, not a limit oracle or a proof of a universal limiting mixture.

## Verification and priority

All arguments after §1 are independently supplied/checked from the exact stochastic rule and elementary max-plus geometry; ∑ (4N+1)^(j−1) e^(−cjN) convergence and row product can be checked directly. Inputs are the previously reviewed score/laminate theorem and the standard BK and Hoeffding inequalities. The paper already presents the algebraic constructions in Part III and IV; this is an independent proof-completion/audit for that regime, not a novelty claim. The proposed liquid and speed-N tie results remain unaudited. No end-to-end Lean verification; original principal source still partial.
