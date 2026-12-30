# Native spatial Haar: exact analytic high-monitoring Rényi decay spectrum and a second-order freezing point at entropy order one

**Sai Suhas Rangineeni**

Written mathematical proof, independent internal audit PASS. No full Lean formalization, external novelty assurance or positive-phase lifetime claim.

Same native 1D ordinary iid finite-d Haar U(d²) brickwork with independent rank-one computational site monitoring probability p, all controls/masks/outcomes recorded, actual Born trajectories from maximally mixed. T counts individual matching layers. Fix d≥2, use natural log Rényi entropies S_a for orders a∈[0,∞] with S_0=ln rank, S_1 von Neumann, S_∞=−ln λ_max, and define h_{T,a}(p)=lim_{L→∞,even} E S_a(ρ_Q(T))/L. The root and gauge/graph laws refer to directly previous independently audited proofs:

- /agent_notes/quantum_dec24_native_high_monitoring_exact_leading_rate_326.md, all-d entropy potential and root graph.
- /agent_notes/quantum_dec24_native_high_monitoring_renewal_analytic_exponent_326.md, exact barrier renewal for von Neumann, analytic root and q² cancellation (independent FULL PASS).
- /agent_notes/quantum_dec24_global_haar_exact_renyi_root_spectrum_330.md, rank-two spherical g_a family and arbitrary-basis Rényi comparison (independent FULL PASS).
- /agent_notes/quantum_dec24_native_high_monitoring_renyi_spectrum_330.md, native all-order leading coefficient and concavity (independent FULL PASS).

The new theorem upgrades the all-order coarse limiting coefficient to exact fixed-q temporal roots, and their dependence on entropy order.

## 1. Exact result and scope

There exists q_0>0, for each fixed finite d≥2, such that for 0<q=1−p<q_0 all temporal root limits

 r_{d,a}(q)=lim_{T→∞} h_{T,a}(1−q)^(1/T)

exist, with thermodynamic L→∞ first. For 0≤a≤1 they are exactly q/w_{d,a}(q), where w_{d,a} is the unique nearby positive simple root of the explicit positive irreducible-slab renewal generating function in Section 4. For a≥1, including a=∞, r_{d,a}(q)=r_{d,1}(q). For every fixed a, the normalized root r_{d,a}(q)/q extends real analytically to q=0, and

 r_{d,a}(q)=2 λ_{d,a} q + O_{d,a}(q³),

where λ_{d,0}=1, λ_{d,a}=d/(d+1) for a≥1, and for 0<a<1

 λ_{d,a}=d [Γ(d+1−a)Γ(d²)/(Γ(d)Γ(d²+1−a))]
            [Γ(d−1+a)Γ(d²−1)/(Γ(d−1)Γ(d²−1+a))].

In particular no q² term for every order, as in the von Neumann theorem. This matches the previous leading coefficient spectrum but supplies actual temporal-root existence and analytic behavior for small fixed q.

At every such fixed q>0 the actual root r_{d,a}(q) is continuous on a∈[0,∞], strictly decreasing on [0,1], real analytic on a∈(0,1), and constant on [1,∞]. Moreover it is continuously differentiable at a=1 with derivative zero, but not twice differentiable there: its left second derivative is strictly positive and its right second derivative is zero. Equivalently the positive logarithmic decay rate −ln r_{d,a}(q) has vanishing first derivative at order1, strictly negative left second derivative and zero right second derivative. This is an entropy-**order** freezing point for the temporal root of the mean entropy (not an ordinary measurement-induced phase transition or equality of finite-time Rényi entropies). The Hill/Rényi entropy order here refers to the entropy of actual normalized posterior on each record, then averaged, not logarithm of annealed purity.

No claim of continuation beyond the small-q high-monitoring neighborhood, exact threshold, positive h∞, positive-phase passive lifetime, finite-ring joint L,T limit, or uniformity in growing d. The real analytic extension in order beyond 1 below is a potential-based continuation and is explicitly **not** the actual higher-order entropy root, which freezes.

## 2. Rank-two slab scalar for all positive orders below one

For 0<a<1 recall s=2(1−a), g_a(B)=sqrt(b_1 b_2) sinh(sx)/(s sinh x), x=.5 ln(b_1/b_2)≥0, with continuous value at x=0 and zero if rank≤1. From the audited global Rényi proof, g_a is homogeneous, nonnegative, coordinatewise increasing, concave on PSD 2×2 matrices, and ≤Tr B/2. Concavity proof uses g_a(b_1,b_2)=(b_1 b_2)^a ∫_0^1 [t b_1+(1−t)b_2]^{s−1} dt, for a≤1/2 as weighted geometric mean of linear positive functions, for a≥1/2 as weighted geometric mean of concave geometric and harmonic means. At a=1 use the previous g_1 with x/sinh x. For reference rank≤d and ANY fixed orthonormal basis, sum over coordinate pairs F_a(A)=Σ_{i<j}g_a(P_ij A P_ij) is comparable above/below to the entropy perspective Tr A S_a(A/Tr A), with positive constants depending only on d,a. This is already proved in the audited global theorem Section2, and for a=1 in the native inverse-compression comparison. In particular F_a≤(d−1)/2 on trace-one, and S_a≥c_{d,a} g_a(PAP) for every pair. If reference rank≤d and basis fixed after some history, these constants are independent of later physical dimension or basis labels.

For an interior irreducible slab C from one wire to one wire, use the exact right-invariant Kraus measure μ(dy)=product Haar×counting measured outcomes from the previous renewal Section3. On any fixed rank-two input subspace, F_y is d×2, B_y=F_y†F_y, right conjugation invariant under μ. The spherical product identity at parameter s from the audited Rényi proof gives

 ∫ g_a(F_y A F_y†) μ(dy) = c_a(C) g_a(A),
 c_a(C)=∫ g_a(B_y) μ(dy).   (1)

Indeed conditional relative eigenorientation is Haar on U(2); with normalized radial variables x,y, cosh z=cosh x cosh y+sinh x sinh y V (V uniform [−1,1]), and integrating sinh(sz)/(s sinh z) gives product of the two spherical factors exactly. Cases x,y=0 by continuity, singular B or A gives zero where needed. Right invariance also makes c_a(C) independent of which two physical input columns are chosen. Since μ is complete (∫B=I₂), g_a≤Tr B/2 implies 0≤c_a(C)≤1. The rank-two coefficient is **actual Born** when propagating a projected reference pair: if A_y is full unnormalized output reference matrix and p_y=Tr A_y its actual probability density, multiplying g_a(PA_yP/p_y) by p_y exactly gives g_a(P A_y P). Projection commutes with the physical instrument, hence (1) applies to that projected purification, not to an artificial conditioned/postselected state. Across arbitrary efficient instruments on the purifying physical side with no new reference input, g_a of each fixed pair cannot increase in conditional expectation by concavity/homogeneity and trace preservation. Summing pairs likewise. Thus all endpoint/prefix/suffix and interior-scalar inequalities of previous renewal proof hold verbatim with g_a and c_a(C), for 0<a≤1.

For a length-one irreducible (clean gate), c_a(C)=λ_{d,a} by the audited rectangular Haar result: if E=P_out is rank d projector in ambient D=d², Haar columns u,w give X=||P_out u||², W=||projection of w onto range(P_out)∩(P_out u)^⊥||². The pure-input rank-two limit yields single-outcome coefficient E X^{1−a} W^a. X and W are independent Beta(d,d²−d) and Beta(d−1,d²−d) by Haar column conditioning (conditional law of W independent of u). Summing d measured outcomes gives the displayed λ_{d,a} by beta moments. It lies in [d/(d+1),1] for a∈[0,1], decreasing strictly on that interval (for a=0 continuity below; clean coefficient nondegenerate). At a=1 it is d/(d+1) and for all fixed finite d strictly <1.

## 3. Hartley order zero: generic full rank of connected one-in/one-out slabs

For any connected interior graph C with a specified incoming and outgoing d-level halfedge, and any fixed measured outcome vector after source gauge, the effective Kraus F_y:d→d is generically full rank d. This statement is valid even if there is no strictly directed open path; the undirected component connectivity is enough for the following polynomial witness.

Choose a simple undirected path joining the boundary halfedges, passing through distinct gate vertices in the component. At each path gate temporarily replace its 4-leg Haar tensor by an ARBITRARY complex d²×d² tensor whose two path-leg indices are identified by δ_{ij}; every other incident leg fixed to computational 0 if it is an unused open edge or a pure reset input, and fixed to its specified measured outcome value if a measured output. At a vertex where the path uses both inputs or both outputs the same delta is simply a Bell-type bra/ket, unnormalized; no causality claim about that arbitrary test tensor is needed. At every nonpath gate fix all open legs to 0, all pure inputs to their known reset ket, all measured outgoing legs to their specified values, taking the corresponding single-coordinate tensor entry equal to 1 (others zero). Adjacent nonpath endpoints of unused open wires agree at 0. Closed wires have already been split by source gauge, so measured sink inputs are independently reset |0> and do not impose any inconsistent value. At the two distinguished halfedges keep the free indices. The contraction of these test tensors along the simple path gives exactly the d×d identity between the free input/output indices, because the deltas identify a single chain coordinate, regardless of turn orientations. Unused edges are all fixed; no unintended loop factor, cancellations or mixtures appear. Test tensors need not be unitary: they only exhibit a nonzero holomorphic polynomial.

Indeed each entry of the unnormalized Kraus F for fixed label vector is a polynomial in complex gate entries, not their conjugates, since it is a pure-vector amplitude obtained by multiplying tensors, reset kets and measured bras. Therefore det F is a polynomial that is not identically zero by that witness. The product of unitary groups U(d²) is holomorphically/Zariski dense in the corresponding matrix space: if a holomorphic polynomial vanishes on U(N), compose with exp(iH) for a real basis expansion of Hermitian H near 0. It vanishes on an open real cube of N² coordinates; repeated one-variable holomorphic identity theorem extends the zero to an open complex cube. The complex span of Hermitian basis is M_N(C), and matrix exponential at 0 is locally biholomorphic, so the polynomial vanishes on a complex open neighborhood of I, hence identically. For multiple gate variables repeat per factor, or use product exponential coordinates. Thus our nonzero determinant polynomial is nonzero at some actual product Haar gate choice. The zero set of the resulting nontrivial real-analytic function on the connected compact product unitary manifolds has Haar measure zero (apply real-analytic zero-set property in local charts to squared modulus). There are finitely many measured outcome vectors in each finite shape, so all their determinants are nonzero simultaneously for almost all gates. In particular under actual Born weighting the rank failure has probability zero: Haar-null sets remain null after bounded measurable outcome weights. A rank failure could also have zero branch probability, harmless.

For the clean prefix/suffix gates, the same generic rank fact follows even more directly from nonzero determinant of d×d truncation (there is a unitary mapping the selected d input basis vectors into selected d output rows), and first prefix measurement leaves π_d. It follows that along every assembled sequence of interior irreducibles and fixed prefix/suffix in renewal lower bound, the final conditional rank exactly d almost surely, so contribution S_0=ln d. For Hartley upper, any component's entropy per top root is ≤ln d, and we may simply set all slab scalars to1. Therefore the previous mask renewal proof is valid for a=0 with c_0(C)=1 and λ_{d,0}=1 exactly. We neither assert rank is continuous at pure states nor assume every general open-component Hartley rank saturates arbitrary min cuts; only the single-path transfer-rank witness and trivial root upper are needed here.

Moreover for any fixed interior shape and a∈(0,1) approaching0, B_y positive definite on every fixed 2D input subspace almost surely by full rank just proved. Then g_a(B_y)→Tr B_y/2 (s→2) and 0≤g_a≤TrB_y/2. Completeness ∫TrB_y/2=1 yields c_a(C)→1 by dominated convergence. This gives continuity of actual scalar at Hartley endpoint without entropy continuity assumptions.

## 4. Exact root generating functions and order analyticity

Use the geometric definitions and incidence weights of the independently audited previous renewal Sections2,4: barrier at temporal cut with three consecutive unit widths, clean singleton rows on either side, no other cross-edge shared, q assigned to outgoing halfedge only; unique prefix/interior/suffix parsing. Let

 𝒜_a(w,q)=Σ_{interior irreducible rooted shapes C} c_a(C) q^{k(C)} (1−q)^{f(C)} w^{n(C)},

where n layers, m=n+k counted open edges excluding incoming and including outgoing, f measured incident wires counted once, no internal barrier. For a=0 use c_0(C)=1. Same shape coefficient A_{n,a}(q)=q^n [w^n]𝒜_a and U_{n,a}(q)=[z^n](1−Σ A_{n,a}z^n)^−1. Previous graph proves k≥floor(n/3), rooted count ≤C16^{n+k}, f≤4(n+k); these bounds are independent of d,a. Since 0≤c_a≤1, normalized series absolutely converges uniformly for |w|≤2, |q|≤q_* small, including complex w,q. At q=0 only length1 k=0 terms remain, so 𝒜_a(w,0)=2λ_{d,a} w. This convergence as q→0 to length1 polynomial is uniform for real 0≤a≤1 because all scalar and combinatorial bounds are independent of a. Since λ_{d,a}∈[2/3,1], Rouché on |w|=1 gives a unique simple positive real zero of 1−𝒜_a inside that disk for real q>0 sufficiently small, with a small-q threshold chosen uniformly over 0≤a≤1. More precisely use uniform difference from 2λw, whose |1−2λw|≥1/3 on |w|=1; root close to w0∈[1/2,3/4], real by conjugation, positive by closeness, and derivative in w strictly positive at root by positive coefficients and nonzero length1 term. Call it w_{d,a}(q).

The simple-pole asymptotic from the previous theorem gives lim U_{n,a}^(1/n)=q/w_{d,a}(q). All endpoints/zero-barrier normalized shape series Q/P/S converge at radius greater than this w-root, by same k bound; no quantum dimension/order assumption enters their counts. For 0<a≤1 the full entropy upper is C_{d,a}(N_T+Σ P_l U_{n,a} S_r) by pair-potential propagation and trivial per-root bound no-barrier, with actual Born weights; for a=0 the same upper holds via trivial root entropy and c_0=1. Lower by fixed prefix length2 + suffix length1 and arbitrary interior sequence as before. For a∈(0,1], choose rank-two reference pair after first prefix gate (g_a=1/d), propagate λ_{d,a}² × product of interior c_a exactly; entropy dominates this pair's g_a. For a=0 previous Section3 gives entropy ln d for each such component. Thus h_{T,a}≥c_{d,a}(q) U_{T−3,a} for all a∈[0,1] with positive constants independent of T, and upper ≤C_{d,a}(q)(q/w_{d,a})^T. The thermodynamic limit and additivity of all S_a follow from prior component counting (Hartley continuity not assumed). This proves exact temporal root.

For **order analyticity**, define complex order ζ on strip 0<Re ζ<2. Set s=2(1−ζ) and for positive B

 g_ζ(B)=sqrt(det B) [∫_0^x cosh(st) dt]/sinh x,

with limit at x=0, and zero at rank≤1. This is entire in ζ for fixed positive B and for fixed singular B by prescribed zero. For real 0<ζ≤1 it is the existing function; for 1<ζ<2 it equals g_(2−ζ) by evenness in s. For complex ζ in that strip, the inequality |cosh((u+iv)t)|≤cosh(u t) follows by elementary squared modulus formula. Hence

 |g_ζ(B)|≤sqrt(det B) ∫_0^x cosh(Re s ·t)dt/sinh x
          =g_(Re ζ)(B) ≤TrB/2.

For real Re ζ>1 the last inequality is symmetry to 2−Re ζ∈(0,1). Bound independent of Im ζ and B shape. Integrate with respect to each finite slab Kraus measure: ∫TrB/2=1. Morera's theorem and dominated convergence (or holomorphic bounded-integral theorem) show c_ζ(C)=∫g_ζ(B) is holomorphic in the strip and |c_ζ|≤1. Singular B no issue because function there zero. The same graph majorant then yields a jointly holomorphic function 𝒜_ζ(w,q) on |w|<2, |q|<q_*, 0<Re ζ<2 (normal locally uniform series, finite shape terms holomorphic). This also proves uniform convergence of derivatives on compact neighborhoods by Cauchy.

For any fixed small q as chosen above, the positive simple root for real ζ∈(0,1] has nonzero ∂_w𝒜; holomorphic implicit theorem gives locally jointly analytic w_{d,ζ}(q) near each pair of real parameters, including analytic extension of this **potential root** through ζ=1 (symmetry c_ζ=c_(2−ζ) and positivity for real ζ∈(1,2) likewise). These local roots agree on overlaps near real parameters by uniqueness. In particular w_{d,a} and r=q/w are real analytic in a∈(0,1), and for each fixed real a including0 analytic in q near0 (for a=0 the coefficient series simply all c=1; apply same implicit theorem).

At a↓0, each c_a→1 by Section3, and uniform majorant gives 𝒜_a→𝒜_0 uniformly on |w|≤1 for fixed small q by dominated convergence of absolutely summable shape series. Roots converge to w_{d,0} by uniqueness (or Rouché on a small circle around its simple root). At a↑1 continuity follows similarly from g_a→g_1 or joint analyticity. Therefore r continuous through both endpoints.

## 5. Higher orders a≥1: exact conditional Jensen lower with unpowered mask weights

By S_a≤S_1 pointwise and additivity, limsup h_{T,a}^(1/T)≤r_{d,1}. Obtain reverse liminf using exactly the selected one-top-root prefix/suffix/interior component family from the previous renewal lower, applying Jensen **within each fixed mask component's own actual normalized Born ensemble**. Such a component has reference rank≤d after prefix outgoing bottleneck, hence throughout and at end. For any specified sequence C_1,…,C_m of interior irreducible shapes, the actual mean von Neumann entropy of its isolated component satisfies

 E_Born S_1 ≥ c_d λ_{d,1}² ∏_{i=1}^m c_1(C_i),

by fixed projected pair propagation from first prefix gate. Here c_d>0 includes 1/d and entropy comparison; no mask occurrence probability is included in E_Born. Let ε=1−λ_max of final normalized posterior. For each fixed δ∈(0,1), S_1≤h(ε)+ε ln(d−1)≤K_{d,δ} ε^(1−δ); h is binary entropy in nats, last inequality bounded on compact interval and holds near zero because ε ln1/ε=o(ε^(1−δ)). Jensen under the normalized component law yields

 E_Born ε ≥ (E_Born S_1/K_{d,δ})^{1/(1−δ)}
            ≥ c_{d,δ}' (∏ c_1(C_i))^β, β=1/(1−δ)>1,

absorbing λ² into c' (constant independent of the shape sequence and T). S_a≥S_∞=−ln(1−ε)≥ε for all a≥1. Multiply this conditional lower by the **unmodified** exact mask weights q^m p^f of all assembled slabs and prefix/suffix, then sum their disjoint rooted component occurrences. There is no division by a rare event, and the mask probabilities are not raised to β. Define the new positive renewal normalized shape series 𝒜_(β)(w,q) by replacing c_1(C) with c_1(C)^β (0^β=0). Its coefficients are again bounded by the common majorant, and as β↓1 the series converges uniformly on |w|≤1 to 𝒜_1. For β sufficiently near1 (at each fixed q), Rouché around the original simple root and on |w|=1 guarantees a unique positive simple nearby root w_(β)(q) with w_(β)→w_{d,1}; positivity derivative from nonzero clean term, same simple-pole coefficient argument. (Alternatively choose q_0 small enough for β in compact [1,1+ε] by continuity of length1 λ^β.) The actual entropy lower is

 h_{T,a}≥ c_{d,δ}' q³ p⁵ U_{T−3,(β)}(q),

where U_(β) is the exact positive renewal sequence with coefficients c_1^β, and all shape enumeration/endpoint incidence weights unchanged. Hence liminf≥q/w_(β)(q). Let β↓1 after T→∞, obtaining liminf≥r_{d,1}. Together with upper this proves exact freezing for all a≥1 incl ∞. No concavity of S_a is asserted above1 and no constant-factor comparison at all T with a=1 mean entropy is required.

## 6. Strict monotonicity, curvature at order one and cancellation of the q² term

For real a∈(0,1], the integrand g_a depends monotonically on s=2(1−a)≥0: sinh(sx)/s=∫_0^x cosh(st)dt increases in s, strictly for x>0. Thus every c_a(C) is nonincreasing in a on [0,1] (endpoint0 by limit). For a fixed clean length-one shape the effect B is a rank-two compression of a rank-d projection in dimension d², and has unequal positive eigenvalues with positive Haar probability: choose first unit column in projection range, second orthogonal column as equal normalized combination of another range vector and an exterior vector, giving B=diag(1,1/2); a neighborhood preserves positive unequal eigenvalues. Haar measure has full support. Therefore c_a=λ_{d,a} is strictly decreasing on [0,1] by the same integral (including a=0 from continuity; for any positive a the integrand strictly below its s=2 endpoint on that neighborhood). With positive q,p, the length-one term of 𝒜 has strictly decreasing coefficient. All other terms weakly decrease. Hence for w>0, 𝒜_{a_1}(w,q)>𝒜_{a_2}(w,q) whenever 0≤a_1<a_2≤1. As each positive generating function increases strictly in w, its root w_{d,a} increases strictly with a; r=q/w strictly decreases. The right actual branch a≥1 is constant by Section5.

Analytic evenness c_ζ=c_(2−ζ) gives ∂_a𝒜_a(w,q)|_{a=1}=0. Differentiate the integrand twice at1 (permitted by holomorphic integral and uniformly convergent graph derivative bounds, Section4). For B>0 and x>0,

 ∂_a² g_a(B)|_1 = (4/3) sqrt(det B) x³/sinh x >0,

using either the Taylor expansion sinh(sx)/(s sinh x)= x/sinh x + s² x³/(6 sinh x)+O(s⁴), s=2(1−a), or differentiating integral cosh. At x=0 this derivative is0, and at singular B it is0 by definition. Thus all c_a(C) have nonnegative second derivative at1, and the clean length-one coefficient strictly positive second derivative (nondegenerate neighborhood just proved). For w=w_{d,1}(q)>0,q>0,p>0,

 ∂_a² 𝒜_a(w,q)|_1 >0.

Implicit differentiation in a of the analytic root yields w'(1)=0 and

 w''(1)=− [∂_a² 𝒜_a(w,q)]/[∂_w 𝒜_a(w,q)] at a=1 <0,

since ∂_w positive. The potential-based analytic r=q/w has derivative0 and second derivative

 r''(1)= q [∂_a² 𝒜_a(w,q)]/[w² ∂_w 𝒜_a(w,q)] >0.

This is the actual left derivative behavior through a≤1. The actual branch a≥1 has all derivatives zero on the right interior, so r is C¹ at 1 and not twice differentiable there (left second derivative strictly positive vs right zero). Formally its derivative exists at1 and has distinct one-sided derivatives; not merely a failure of an analytic representation. The logarithmic decay rate has left second derivative −r''(1)/r(1)<0 and right 0. This is a rigorously specified second-order nonanalyticity in entropy order at high monitoring, not a singularity of the underlying Born measure or assertion of a measurement-rate critical point.

Finally the q² correction cancellation applies to every a∈[0,1]. The same audited geometric k=1 enumeration from previous renewal Section6 gives exactly length4 widths (1,1,2,1,1), 32 rooted dangling-source/sink shapes as before. For 0<a≤1, source prepares pure reset, sink supplies complete rank-one Haar covariant row instrument with ∫||v||²=d, and homogeneity + Haar invariance gives exactly clean multiplier λ_{d,a} for its preceding branch, using the rank-two rectangular Haar coefficient λ_{d,a}/d. Remaining steps clean. Thus each such slab scalar is λ_{d,a}^4. For a=0 all scalars1 and this equality also holds (λ_{d,0}=1). Length-one coefficient exactly 2λ_{d,a} p² w, so

 𝒜_a(w,q)=2λ_{d,a} w +q[−4λ_{d,a}w+32λ_{d,a}^4 w^4]+O(q²).

At w=(2λ_{d,a})^−1 the bracket vanishes. Simple implicit q differentiation gives w_q'(0)=0 and r=2λq+O(q³). For a≥1 use actual same root as a=1, hence same formula. All analytic arguments on q near0 hold for each fixed a; no claim of uniform asymptotic constants as a varies, though the common small-q root domain was chosen uniformly on [0,1].

## 7. Novelty limits

This extends both the previously audited all-order leading coefficient and the von Neumann fixed-q renewal, not a new rank-two spherical harmonic identity or geometric percolation mapping. Literature comparison must credit Bulchandani–Sondhi–Chalker arXiv:2312.09216 (global truncated Haar, Lyapunov/forced conditioning), De Luca–Liu–Nahum–Zhou arXiv:2312.17744 and Gerbino et al. arXiv:2603.10751 (Born/forced scaling limits), Beenakker arXiv:2501.11085 (truncated matrix entropy), and the standard native Hartley percolation work Skinner–Ruhman–Nahum and dynamical purification Gullans–Huse. The prior notes already inspected these primary sources. The exact fixed finite-d spatial actual-Born all-order temporal rate and its order-one second derivative jump is a distinct scoped theorem candidate; external priority not assured. No actual threshold, low-monitoring passive lifetime, global-Haar replacement or growing-d scaling claim follows.

## AI disclosure

AI assistance was used to develop the mathematical arguments, check their details, and prepare this written proof. The indicated verification is internal mathematical auditing, not full Lean formalization or external peer review.
