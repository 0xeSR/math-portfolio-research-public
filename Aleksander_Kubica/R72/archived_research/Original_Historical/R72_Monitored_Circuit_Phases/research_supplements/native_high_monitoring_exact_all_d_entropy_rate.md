# Actual-Born qubit Haar entropy: exact leading high-monitoring decay coefficient 4/3

**Sai Suhas Rangineeni**

Written mathematical proof. Two internal independent proof audits passed (qubit Sections 1–6 and all-d Section 7), as did the separate derivation of the all-d extension. No full Lean formalization, no external review, no positive-phase lifetime claim.

Use natural logarithms for entropy and rates. Consider the ordinary nearest-neighbor 1D even-periodic brickwork: each layer independent Haar U(4) on the full alternating matching, then independent rank-one computational projective measurements on each qubit with probability p, all outcomes, masks and gates recorded with their actual Born probabilities. Initial physical state is maximally mixed, purified by product reference EPR pairs. Let q=1−p and h_T(p)=lim_{L→∞, even} E S(ρ_Q(T))/L, which exists by the earlier finite-depth entropy-density argument (or the same component expansion for small q below). T counts **individual matching layers**, not two-layer periods.

## 1. Result

There are absolute c,C>0, independent of T≥1 and 0<q≤1/100, such that with p=1−q and

 B(q)=(1+(81/2)q²)(1+(9/2)q)^4,

 c [(4/3)q p²]^T ≤ h_T(p) ≤ C [(4/3)q B(q)]^T.

The upper bound in fact holds on every finite even ring L≥4 under the same schedule, with the same constant (parallel bonds may be kept distinguished); lower bound also holds whenever paths are distinguished, in particular for L sufficiently large at fixed T. Consequently

 (4/3)p² ≤ liminf_{T→∞} h_T(1−q)^(1/T)/q
 ≤ limsup_{T→∞} h_T(1−q)^(1/T)/q ≤ (4/3)B(q),

and both outer q↓0 limits equal 4/3. Equivalently the upper and lower temporal decay rates both have asymptotic −ln q −ln(4/3)+O(q). No assertion that the temporal exponent limit itself exists for each fixed q. In particular the leading coefficient differs from the bare open-path combinatorial coefficient 2 per matching layer; the extra factor 2/3 is true finite-dimensional Born-averaged entropy loss. This is a native spatial circuit high-measurement theorem, not the global Haar toy model. It gives no new boundary of the mixed phase and no positive h∞ lifetime result.

## 2. A rank-two homogeneous entropy potential

For positive 2×2 A with eigenvalues u,v≥0 define

 g(A)=uv (ln u−ln v)/(u−v)
      =∫₀¹ [s/u+(1−s)/v]^(−1) ds,

with continuous extensions g(uI)=u, g(rank≤1)=0. The weighted harmonic mean (a,b)↦ab/(s b+(1−s)a) is nonnegative concave and homogeneous on the positive quadrant: for strictly positive coordinates its Hessian is −2s(1−s)/(s b+(1−s)a)^3 times the outer product (b,−a)(b,−a)^T. The integral is symmetric, concave and homogeneous; its spectral lift is concave on positive matrices (eigenvalue majorization plus symmetry and scalar concavity; for rank-two states all support is a fixed 2D reference subspace). Thus under any efficient instrument applied to the purifying system of a rank≤2 reference state, the expected g of normalized posterior reference states cannot increase: their average is the original reference state, with support within that same rank≤2 subspace by positivity. This works for arbitrary intermediate physical Hilbert space, ancillary pure states and unitary or measured gates, as long as the entire conditional branch is pure and no new reference input is supplied.

For normalized rank≤2 density ρ, W(ρ)=S(ρ) is comparable to g(ρ): there are absolute 0<c_g≤C_g<∞ such that c_g g≤W≤C_g g. To see this, set smaller eigenvalue v∈(0,1/2], u=1−v. The ratio is continuous positive there, has limit 1 at v↓0 because both equal v ln(1/v)(1+o(1)), and finite value 2 ln 2 at v=1/2. Homogeneity extends comparison to the entropy perspective Tr(A)S(A/Tr A). In particular, a single qubit maximally mixed state has g=1/2.

Let F be a 2×2 submatrix from an independent Haar U(4), formed by fixing one input ancilla computational ket and one output computational bra (remaining input/output site unconstrained). For any positive 2×2 A,

 E_F g(F A F†) = (1/3) g(A).   (1)

Proof: write |det F|=sqrt(uv) when u,v are eigenvalues of F†F. For a full-rank A, let a=sqrt(det A)>0 and write its eigenvalues a e^{±x}, x≥0. Define y≥0 by u,v=|det F| e^{±y}. Put φ(x)=x/sinh x with φ(0)=1. Then g(A)=a φ(x). Haar biunitary invariance of F under independent U(2) input/output rotations follows from Haar U(4) invariance under block actions. Conditional on u,v, eigenorientation of F†F is uniform; equivalently the determinant-one representatives of A and F†F have relative Bloch-sphere direction with dot product U uniform on [−1,1]. The determinant-one eigenvalues of F A F† are e^{±z}, where

 cosh z = cosh x cosh y + sinh x sinh y U,

by expanding the trace in Pauli matrices. For x,y>0, conditional expectation

 E_U φ(z) = 1/[2 sinh x sinh y] ∫_|x−y|^(x+y) z dz
          = xy/(sinh x sinh y) = φ(x)φ(y).

For x or y=0 the identity follows directly or by continuity. Consequently E_F g(F A F†)=g(A) E[|det F|φ(y)]. Rank-deficient A follows by continuity and boundedness (F contraction). The squared singular values u,v of this Haar subblock have unordered density 6(u−v)² on [0,1]², standard complex Jacobi law (Kieburg–Kuijlaars–Stivigny arXiv:1501.03910, IMRN 2016, Proposition 2.1/specialization to l=4,m=n=2; exact equation numbering check separately). One derivation: take two independent complex 2×2 Gaussian matrices G,H as vertical blocks of a 4×2 Gaussian matrix, and orthonormalize its columns by right multiplication with (G†G+H†H)^−1/2, giving Haar isometry. The two residual Wishart matrices X=G†G,Y=H†H have densities proportional e^−Tr X and e^−Tr Y on positive Hermitian 2×2 (shape equals dimension); change variables to W=X+Y and Z=W^−1/2 X W^−1/2. For fixed W, Hermitian congruence has real Jacobian (det W)^2 (diagonalize W, multiply its two diagonal scales and the two real off-diagonal scales), whence Z is uniform on 0<Z<I. Unitary eigenvalue change gives squared Vandermonde density; normalization ∫(u−v)^2=1/6. Thus

 E |det F|φ(y) = 6∫₀¹∫₀¹ uv(u−v) ln(u/v) du dv
 = 12[(-1/9)(1/2)−(-1/4)(1/3)] = 1/3.

This yields (1). In a complete one-qubit input/output instrument with the other input a known pure state and the other output projectively measured, its two outcome Kraus matrices F_j both have this law. The input can be any rank≤2 purification, including prior conditional histories independent of fresh Haar. Homogeneity gives for actual outcome probabilities p_j=Tr(F_j ρ F_j†),

 E_Haar Σ_j p_j g(F_j ρ F_j†/p_j) = (2/3) g(ρ).   (2)

Zero outcome weights are omitted. This is **actual Born weighting**, not forced/postselected trajectory average. The normalized output eigenvalues equal those of the updated reference by branch purity. Equation (2) is a multiplicative exact conditional expectation for every state, not merely at π or asymptotically. Iterating along an isolated directed path gives mean g=(1/2)(2/3)^(T−1) from a first-layer surviving maximally mixed qubit; entropy comparison gives matching constant-factor bounds for the mean entropy.

## 3. Native fixed-mask component decomposition

Fix the entire Bernoulli mask pattern. Make a graph of all Haar gates as vertices at layers s=1,…,T. For each unmeasured interlayer physical wire, put an undirected open edge between its two adjacent gate vertices. For every unmeasured terminal site, put an open top leaf edge to its distinct terminal leaf. Measured wires are absent/closed. Bottom EPR reference legs enter layer-one gates and are not counted as random open edges. All gate vertices have ≤4 possible incident random wire ports; in the first layer the two bottom legs are not Bernoulli variables, and measured terminal output ports are closed. Distinguish physical wire labels so parallel edges (if any) are distinct.

For each fixed outcome record and mask the unnormalized global pure Choi vector is a tensor product over the open components, times known measured top computational kets. Each closed interlayer wire inserts the rank-one bra |j><j| with output bra in source component and input ket at sink (possibly same component by an alternate path). To see ensemble factorization exactly, fix all outcome labels, replace the input ket of each measured incoming port by |0> and absorb the known local unitary sending |0> to |j> into the right side of its fresh receiving Haar gate. For each fixed outcome vector these are deterministic right multiplications, preserving product Haar measure bijectively. After this change all measured output bra labels belong only to the gate/component on their source side; input ancillas on measured edges are |0>. Each component is a normalized causal instrument with independent Haar gates at its vertices, its bottom EPRs, pure resets on missing inputs, and own projective output bra labels; summing those labels and integrating gates gives total probability 1 by trace preservation. Components can interleave in time but have no shared quantum wire, no shared gate variables and no shared outcome label after the measure-preserving gauge. Hence the **joint Born law of the relabeled component ensembles** is their product. The conditional entropy is invariant under this reparametrization and additive over components. In particular its fixed-mask mean is the sum of nonnegative weights w(C), the entropy averaged in the separate causal instrument of C, determined only by the open component shape including positions of its incident closed ports. Components touching neither bottom nor both bottom/top carry no reference-to-physical entanglement: if no bottom they have no reference factor; if no unmeasured top output the physical output is only a fixed product of measured kets and norm scalar. Only active components touching layer 1 and a top leaf contribute.

For component C let o≥1 be its open top leaf count, e internal open edge count. For active C, every temporal interface r=1,…,T−1 has w_r≥1 open crossing edges of C (connected path from top to bottom), and w_T=o≥1. Then m=e+o=Σ_{r=1}^T w_r≥T; write k=m−T≥0. At most k interfaces have width≥2. A gate layer s∈{2,…,T} with w_{s−1}=w_s=1 consists in C of exactly one gate incident to both unique crossing wires, with one open input and one open output; otherwise the component would be disconnected across this layer. There cannot be an additional vertex in C in that layer, as it must be incident to at least one open wire and all two open endpoints already belong to that one gate. At every such layer the other input is a reset pure state, the other output is projectively measured. At least n_clean≥T−1−2k of layers s meet this criterion.

If n_clean>0, the topward evolution after the first single-width input interface has only one qubit entering that time slice. All bottom reference inputs have already occurred; there are no new ones at later layers. Conditional on the earlier component history, its joint state with the component reference is pure, and reference Schmidt rank is at most 2. All other inputs to later component gates are either open previous wires or reset pure states. At each clean gate step (2) applies, conditional on prior history; between these steps an arbitrary efficient instrument cannot increase expected g by Section 2 concavity on the fixed rank≤2 reference support. There is no dependence on future outcomes in these conditional averages; all future gates and outcomes are integrated with their actual law. At final time conditional reference rank still ≤2, even if multiple top outputs. Using g≤1/2 on normalized rank≤2, this proves w(C)≤(C_g/2)(2/3)^n_clean. If n_clean=0 then trivial w(C)≤o ln 2 by physical top dimension, and T−1−2k≤0. Combining cases with λ=2/3 and absolute C_0=max(ln 2,C_g/2),

 w(C)/o ≤ C_0 λ^(T−1−2k).   (3)

A negative exponent here is deliberately allowed, simply a weaker upper bound when substantial excess edges exist. We do not infer entropy decay from any individual singular value or Hartley rank alone.

## 4. Upper count, with arbitrary nonmonotone spanning paths and all excess branches/cycles

Assign each active component's weight w(C) equally to its o unmeasured terminal sites. Total mean entropy density is average over L possible terminal roots of the expected weight at that root, where a root that is measured or belongs to inactive component contributes zero. Fix a terminal root. Its active component contains a simple path through gate vertices from the gate immediately below that leaf at layer T to some layer-one vertex, ending at its first visit to layer 1. The internal length ℓ=T−1+2a for integer a≥0 (a upward/backwards temporal steps, remaining downward). At each step there are at most two physical edge choices of given direction. Therefore the number of such paths is at most 2^(T−1+2a) binom(T−1+2a,a), even allowing non-simple paths in this upper count. Include the fixed terminal leaf edge, so path has T+2a open edges in total. An active component with total T+k open edges has j=k−2a≥0 additional open edges (including other top leaves and arbitrary branches, backtracking, and cycles).

For each specified simple path with top leaf, bound the number of connected extensions by at most binom(4(T+2a+j),j). Indeed explore all incident potential wire edges of its visited vertices in a fixed deterministic slot/queue order, querying unknown edges once and skipping path edges known open. For each newly queried open edge mark a 1 and add its other endpoint if new; mark 0 otherwise. This finds every additional open edge, including cycles, because the graph is connected. Each additional edge discovers at most one new vertex; the visited gate count is at most T+2a+j. Each gate has ≤4 potential wire slots (leaf edges count one); no need query leaves (degree1). The number of queries is ≤4(T+2a+j). Pad the binary encoding with zeros to that length; exactly j ones. Given the path and bits one reconstructs its unique extension by deterministic exploration until the queue empties, so this is an injection. One may choose a canonical simple path per component, or overcount all paths, both valid. All bounds are uniform in ring L (physical edge identities distinguished).

The probability of any particular component occurrence is q^(T+2a+j) p^(number of incident closed edges)≤q^(T+2a+j) by independent masks. Conditional component weights depend only on its shape, not the rest of the mask, by Section 3. Thus summing (3) over all possible active rooted components and overcounted paths yields

 h_{L,T} ≤ C_0 q^T 2^(T−1) λ^(T−1) ×
 Σ_{a,j≥0} (4 λ^(−4) q²)^a (λ^(−2)q)^j
 × binom(T−1+2a,a) binom(4(T+2a+j),j).

This identity of exponents uses k=2a+j. Since λ=2/3, 4λ^−4=81/4 and λ^−2=9/4. With x=(81/2)q², y=(9/2)q, and B=(1+x)(1+y)^4, positivity of binomial expansions bounds each summand by

 2^(-a-j) (1+x)^(T+2a+j)(1+y)^(4(T+2a+j))
 = B^T (B²/2)^a (B/2)^j.

For q≤1/100, B≤(201/200)(21/20)^4<5/4; in particular B²/2≤25/32<1 and B/2≤5/8<1. The double sum is bounded by (256/21) B^T. Absorb constant 2^(−1)λ^(−1) and C_0 to obtain the theorem upper bound uniformly in L,T. The graph includes undirected active paths, not only directed ones. It does not assume no branching, no winding, or disjoint root components.

## 5. Lower bound via genuinely disjoint isolated directed path occurrences

Fix a terminal site root. Consider every strictly downward path from its layer-T gate to layer1. Exactly 2 choices at each of T−1 steps give 2^(T−1) paths, all simple and distinct as physical wire sets. Include the terminal edge (T total open edges). Demand that every other potential random wire incident to the path's T gate vertices be measured. Then these vertices and root form an isolated component: first vertex has its two initial EPR legs, and each remaining gate has one retained incoming wire, one pure reset input. Every gate has one retained outgoing wire and one measured output, including the final gate. Thus at most (T−1)+T=2T−1 closed incident wires are required (an overlap only reduces their number), probability at least q^T p^(2T). The events for distinct paths with same root are disjoint, since the occurrence specifies a unique path component rooted there. Their locations may overlap across different terminal roots, but the lower bound sums weights per site linearly, without incorrectly asserting independence. A path contains exactly one top leaf, so its entire component entropy is assigned to that root.

First gate receives π_4 as physical mixed input, hence after Haar U and measuring one output qubit, the other output is exactly π_2 on both outcomes (reference conditional purification arbitrary). Every later path gate is the one-in/one-out Haar instrument in (2) under the exact gauge law. Consequently its mean entropy is at least (c_g/2) λ^(T−1). Per rooted site, the expected total contribution of these disjoint events is ≥(c_g/2) λ^(T−1) 2^(T−1) q^T p^(2T), which gives the lower bound with absolute c>0. In the thermodynamic-first limit these paths and masks have no seam ambiguity; on finite L≥4 their physical wire identities can already be distinguished.

## 6. Prior-art boundaries

Kieburg, Kuijlaars, Stivigny, “Singular value statistics of matrix products with truncated unitary matrices,” arXiv:1501.03910 (IMRN 2016), classical exact singular-value ensemble, is credited for Jacobi law. The 2×2 radial integral is elementary proof of a standard spherical-function multiplicativity on determinant-one matrices (no novelty for spherical harmonic analysis claimed). Beenakker, “Entropy and singular-value moments of products of truncated random unitary matrices,” arXiv:2501.11085 (PRE 2025), studies entropy of products of truncated unitaries in a large-dimension/length double scaling. “Random-matrix models of monitored quantum circuits,” arXiv:2312.09216 (J Stat Phys 2024), studies global-Haar monitored models, fixed measurement counts and random-matrix purification, not the spatial component counting here. Skinner–Ruhman–Nahum arXiv:1808.05953 and Gullans–Huse arXiv:1905.05195 establish percolation/Hartley and dynamical purification context. The earlier internal portfolio high-monitoring component factorization and monotonicity theorem is the gauge source of Section 3; this is a new quantitative application and not a second novelty claim for the gauge. Focused primary search found no exact coefficient 4/3 for the native spatial actual-Born entropy exponent at p↑1, but no exhaustive priority assurance. No claim that the percolation transition is at the coefficient's root or that this controls the low-monitoring phase.


## 7. All finite local dimensions: coefficient 2d/(d+1)

This extension retains the same ordinary brickwork and measurement schedule, with local dimension d≥2 fixed, independent Haar U(d²) on each matching pair, and recorded rank-one computational-basis projective observations (d outcomes). Constants may depend on d; entropy uses nats. Let λ_d=d/(d+1). Strengthening Section 1, for absolute range 0<q≤1/100 and all T≥1,

 c_d [(2λ_d)q(1−q)²]^T ≤ h_T(1−q) ≤ C_d [(2λ_d)q B(q)]^T,

where B(q) is unchanged from Section 1. Thus the matched limiting leading coefficient is exactly 2d/(d+1) for **every fixed finite d**, approaching the combinatorial value 2 only as d→∞. The order is finite d fixed, thermodynamic L→∞ first, temporal T→∞ second (liminf and limsup separately), and finally q↓0. No uniformity in diverging d is asserted. This provides a direct analytic finite-dimensional correction to the leading high-monitoring entropy decay on the native spatial model.

### 7.1. The exact rank-two rectangular-Haar contraction

Let F be the d×2 compression of independent Haar U(d²) to a fixed 2-dimensional subspace of one input qudit with the other input fixed pure, and a fixed measured output ket on one output (the other output qudit unrestricted). This is a fixed d-row, 2-column Haar subblock up to deterministic left/right rotations. B=F†F is a positive 2×2 contraction, a.s. full rank, whose eigenorientation conditional on the eigenvalues is Haar on U(2) by right invariance. The proof of (1), using only the 2×2 determinant-one radial identity, applies to A^{1/2} B A^{1/2}, whose nonzero eigenvalues agree with F A F†. For every positive 2×2 A,

 E g(F A F†) = γ g(A), γ=E sqrt(det B) φ(.5 ln(b_1/b_2)).

Here g on rank≤2 matrices acts on the two nonzero eigenvalues including zeros. γ can be evaluated without a Jacobi integral, for all d. Take A_ε=diag(1,ε), ε↓0. Since B≤I, A_ε^{1/2} B A_ε^{1/2}≤A_ε, hence its eigenvalues are coordinatewise no larger. The harmonic-mean integral makes g coordinatewise monotone, so the ratio g(F A_ε F†)/g(A_ε) lies in [0,1]. For B full rank, B_11>0, and the larger eigenvalue of A_ε^{1/2} B A_ε^{1/2} tends to B_11 while the smaller is ε det B divided by the larger. Substituting in g, with g(A_ε)=ε ln(1/ε)/(1−ε), shows the ratio tends to det B/B_11. Bounded convergence therefore gives

 γ=E det B/B_11 = E[B_22−|B_12|²/B_11].

Write c_1,c_2 for the first two relevant full Haar columns in dimension D=d², and P for projection onto the d-dimensional output subspace. Then B_ij=<Pc_i,Pc_j>. Conditional on c_1, the last bracket is the squared norm of the orthogonal projection of c_2 onto W=range(P)∩(Pc_1)^⊥, of dimension d−1 a.s. W lies inside c_1^⊥, since w∈range(P) implies <w,c_1>=<w,Pc_1>. Conditional c_2 is uniform on the sphere of c_1^⊥ of complex dimension d²−1, so the mean bracket is (d−1)/(d²−1)=1/(d+1). Full rank of B holds a.s. because the determinant is a real-analytic nonzero function of Haar U (or direct Gaussian-isometry construction); the set Pc_1=0 likewise has zero measure.

The complete measured-ancilla instrument has d outcomes each with identically distributed F, so summing their true Born probabilities via homogeneity gives exact contraction factor dγ=λ_d=d/(d+1) for every rank-two input, and indeed for every unnormalized projected rank-two component of a larger input with arbitrary reference label. When d=2 this agrees with the earlier explicit Jacobi integral.

### 7.2. Higher-rank potential and principal-compression inequality

For positive A on a fixed d-dimensional space with eigenvalues a_1,…,a_d define

 G_d(A)=Σ_{i<j} g(a_i,a_j).

This is symmetric, nonnegative, homogeneous, coordinatewise increasing and concave in the eigenvalues: every pair term has those properties from Section 2, and summing preserves them. The spectral lift is concave on PSD matrices. It vanishes precisely at rank≤1. It is comparable to the entropy perspective on rank≤d matrices, with constants depending only on d. For normalized A, sort a_1=1−ε and remaining a_j≤ε. If ε≤1/4, for each j≥2 the formula

 g(a_1,a_j)= a_j [a_1/(a_1−a_j)] [ln(1/a_j)+ln a_1]

lies between (1/2)a_j ln(1/a_j) and 2 a_j ln(1/a_j). Indeed a_1≥3/4, a_j≤1/4, the prefactor ratio is between 1 and 3/2, and ln a_1≥ln(3/4) while ln(1/a_j)≥ln4. Interpret zero terms by continuity. The sum of other pairs is ≤(d−2)ε/2 by g(a,b)≤(a+b)/2 (integrated weighted harmonic mean ≤ integrated arithmetic mean). Meanwhile S(A) lies between the tail sum Σ_{j≥2} a_j ln(1/a_j) and that sum plus ε, since −(1−ε)ln(1−ε)≤ε. The tail sum≥ε ln4. Thus G_d and S are comparable near pure states, including equality zero on pure states. Away from purity, ε≥1/4, compactness and continuity of both strictly positive functions give two-sided constant comparison. By homogeneity it holds for all nonzero subnormalized A. Also G_d(A)≤(d−1)Tr A/2.

There is a useful dimension-d inequality for **any** orthonormal basis and 2×2 principal compressions A_{ij} in that basis:

 G_d(A) ≤ Σ_{i<j} g(A_{ij}).   (4)

Proof: scalar g has second integral representation

 g(a,b)=∫₀^∞ [a/(a+s)][b/(b+s)] ds,

by partial fractions or the continuous limit when a=b; if either is zero both sides vanish. For s>0 set D_s=A(A+sI)^−1, positive semidefinite. Let P_{ij} be the orthogonal two-coordinate projection, compressing operators to its range. Inverse compression gives

 P_{ij}(A+sI)^−1 P_{ij} ≥ (A_{ij}+s I₂)^−1,

e.g. by the Schur complement of the positive definite block matrix. Hence

 0≤(D_s)_{ij}≤ A_{ij}(A_{ij}+sI₂)^−1.

Determinant is monotone on positive semidefinite 2×2 matrices in Loewner order (individual ordered eigenvalues are monotone). Integrate determinants, sum over pairs and use the elementary symmetric-polynomial identity Σ_{i<j} det((D_s)_{ij})=Tr(∧² D_s)=Σ_{i<j} [a_i/(a_i+s)][a_j/(a_j+s)]. All terms nonnegative and integrable, yielding (4). This avoids any assumption that the outgoing eigenbasis aligns with the incoming one.

### 7.3. Uniform contraction at every clean gate and arbitrary intervening branches

At a clean d-level gate (one open input/output, other input pure reset, other output measured), let F_j be each d×d Kraus subblock. For arbitrary prior normalized single-qudit ρ with eigenbasis fixed by that history, the nonzero eigenvalues of F_j ρ F_j† are those of the reference Gram A_j=ρ^{1/2} F_j† F_j ρ^{1/2}. By (4), G_d(A_j)≤Σ_{a<b} g((A_j)_{ab}) in that fixed input eigenbasis. For each pair, (A_j)_{ab} is exactly A_{ab}^{1/2} B_{ab,j} A_{ab}^{1/2} for input A_{ab}=diag(a_a,a_b), and B_{ab,j} is Gram of the corresponding d×2 Haar compression. Thus by Section 7.1 and true Born homogeneity,

 E_Haar Σ_j p_j G_d(F_jρF_j†/p_j) = E_Haar Σ_j G_d(A_j)
 ≤ λ_d Σ_{a<b} g(a_a,a_b) = λ_d G_d(ρ).   (5)

This upper is exact equality for rank≤2 (all other pair terms vanish in output spectrum, and Section 7.1 applies directly). For general rank≤d, expected G_d cannot increase under arbitrary efficient physical instruments, since posterior reference matrices average to prior and are supported in a common ≤d-dimensional subspace. The support is chosen after first chronological single-wire bottleneck and can depend on earlier gates/outcomes; all later bounds are conditional on that history. Physical dimension can grow between bottlenecks; reference rank does not grow. Therefore for any active open component with T+k open wires, the exact graph argument of Section 3 gives at least T−1−2k clean gates. If some exist, from first such input the conditional reference rank≤d and expected G_d contracts by λ_d at each clean stage, with other stages nonincreasing. Its initial value ≤(d−1)/2, and entropy is bounded by C(d) G_d. If no clean gates, trivial w(C)≤o ln d and T−1−2k≤0. This yields precisely w(C)/o≤C_d' λ_d^(T−1−2k), for all components, including those with arbitrary branches/cycles.

For an isolated directed path, first layer maximally mixed state π_{d²} and measuring one output leaves the unmeasured qudit π_d exactly on every branch. Choose an arbitrary rank-two reference subspace within its Schmidt support conditional on that first history, and keep it fixed thereafter. Its initial compressed reference matrix is π_2 scaled by 2/d, giving g=1/d. At each subsequent clean gate, projected reference branch is obtained by applying the same physical Kraus to its pure rank≤2 vector. For normalized full posterior reference A_y, project P A_y P onto that fixed subspace. Homogeneity implies E_actual Σ p_y g(P A_y P)=λ_d g(P A_prior P) exactly by Section 7.1 applied to the subnormalized rank-two purification (p_y represents conditional external outcome probabilities of the whole state, but cancels in the homogeneous perspective; equivalently compare unnormalized projected branch). Thus mean g(pair)=(1/d)λ_d^(T−1). By eigenvalue interlacing, the two largest full eigenvalues dominate the compressed pair's two ordered eigenvalues, so G_d(A_y)≥g(P A_y P) by coordinate monotonicity. Entropy comparability gives mean path entropy ≥c_d' λ_d^(T−1), the required lower bound. No input filtering or postselection is performed; projection is only a mathematical lower-bound witness on the reference Gram.

### 7.4. Finish the graph bounds

The fixed-mask component gauge in Section 3 works verbatim for dimension d (replace each measured incoming ket by |0> and absorb a unitary into Haar U(d²); d outcomes per projective measurement, pure resets, trace-preserving complete instrument). Graph widths, top root weights, path counts, BFS extension counts and mask probabilities do not depend on d. Replace λ=2/3 in (3) and Section 4 by λ_d=d/(d+1). The extra-edge coefficients become 4λ_d^−4 q² and λ_d^−2 q, no larger than the qubit coefficients because λ_d≥2/3. Thus the same B(q), same q≤1/100 and geometric constant provide the uniform upper with leading factor 2λ_d q. The lower isolated paths in Section 5 have identical mask counting and just-proved mean weight c'_d λ_d^(T−1). This establishes the stated all-finite-d bounds.

Prior art: this also bypasses direct large-dimension singular-value moment calculations, using only an elementary rank-two spherical identity and conditional Haar-column projection. No novel claim for inverse-compression operator inequality or symmetric concavity facts. The novelty candidate is the matched all-d native spatial entropy coefficient 2d/(d+1), with finite-q upper and lower bounds from an explicit component expansion. The independent proof audit passed; further focused literature comparison is appropriate before claiming priority; no externally validated novelty or phase-boundary claim.

## AI disclosure

AI assistance was used to develop the mathematical arguments, check their details, and prepare this written proof. The stated verification is internal mathematical auditing, not full Lean formalization or external peer review.
