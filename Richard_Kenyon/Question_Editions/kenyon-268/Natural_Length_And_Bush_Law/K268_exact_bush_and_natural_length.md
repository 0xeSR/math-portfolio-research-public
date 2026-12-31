# K268 — exact bush distribution and exact first-order asymptotics

**Status:** new complete written proof candidate, passed separate independent internal mathematical review of §§3–6; no end-to-end Lean claim. It depends on the already internally reviewed K239 candidate for the weighted shell bounds, unparametrized loop convergence, and local Fourier estimates. It does NOT assume the stronger natural-length limit which was removed from the old K239 manuscript. It establishes that missing limit weakly and in the first moment, enough to determine the K268 mass and tail constants and the normalized conditional perimeter law. It does not claim convergence of all positive moments.

## 1. Exact source and first statement

Kenyon, *Spanning forests and the vector bundle Laplacian*, arXiv:1001.4028v3, p. 4, introduction: “What is the distribution of the ‘bush size,’ the finite component of the tree obtained by removing a single random edge?” See https://arxiv.org/pdf/1001.4028v3#page=4 . This question asks the size law, not specifically an explicit elementary expression for its asymptotic constant. The exact determinant probability formula below is unconditional, including the infinite-volume Palm convention. The asymptotics below substantially strengthen the prior conditional answer: an actual exact (continuum-defined positive finite) mass/tail constant and weak conditional perimeter law.

Let T be the full-plane nearest-neighbor UST on Z², almost surely connected and one-ended by the USF theorem (Benjamini–Lyons–Peres–Schramm). Orient toward its end. Let B be the finite component of deleting the outgoing edge of 0; write K=|B| and P=|∂B|, counting edge boundary in the lattice.

**Exact theorem.** Let A_k be a list of representatives of every translation class of finite connected k-site sets S. Choose an arbitrary boundary edge e_S of S. Let U be the transfer-current kernel of the whole-plane UST, restricted to any orientation of the selected edges. Then for all integers k,l≥1
\[
 \Pr(K=k,P=l)=l\sum_{S\in A_k,\;|\partial S|=l}\det(I-U_{\partial S\setminus\{e_S\}}).
\]This is finite, exact and computable as a rational-coefficient polynomial in t=1/π of degree ≤2k+1. In particular p_k is the sum over l=1,…,2k+2, and the law sums to one.

**Proof of Palm and infinite-volume exactness.** Every vertex has exactly one outgoing edge and every unoriented tree edge occurs exactly once as an outgoing edge, a translation-equivariant bijection. For a square Q_N, the number of T edges with both endpoints in Q_N differs from |Q_N| by at most the number of sites in its inner vertex boundary (outgoing edges with tail inside, head outside). Conditional on T, the uniform measures on outgoing edges with tail in Q_N and internal edges have total variation discrepancy at most O(N/|Q_N|), uniformly in T. Taking expectations and using stationarity gives the B law as the limiting tree-edge counting Palm law. Equivalently a fixed horizontal lattice bond conditioned present has the same finite-side law: its two possible directions contribute disjoint equal probabilities by translation and reflection, and at 0 each outgoing direction has one fourth of the joint probability of any shape-independent size/perimeter event by quarter-turn invariance. Since the bond is present with probability 1/2, normalization cancels. The tree is one-ended and both infinite rays merge, so cutting any edge leaves exactly one finite and one infinite component; no probability is missing.

For fixed finite S, connected or not, avoiding all cut edges except one e forces precisely one crossing in a connected tree. The induced restrictions on the two sides must then be trees: a simple path between two vertices on the same side cannot traverse that sole crossing twice. If the outside or inside lattice subgraph is disconnected, the event is impossible. In a finite wired approximation containing S and its neighboring sites, on the sole-crossing event exchange e with another e' of the same cut. It gives a bijection of spanning trees with inverse reverse exchange, hence equal probabilities. Passing to the infinite UST uses convergence of the finite cylinder events (all cut edges finite). Thus the value d(S) is independent of e_S. The transfer-current theorem via inclusion-exclusion gives d(S)=det(I−U_F) with F=∂S\{e_S}; changing orientations conjugates by signs and leaves determinant unchanged. When S contains 0, B=S iff the sole exit's inside endpoint is 0: every site in S must reach the infinite end by that exit, and a ray from outside cannot enter and leave that edge without repeating it. Sum over placements of S containing 0, translating each possible inside endpoint to 0. Each boundary edge counted exactly once, even if multiple boundary edges share a vertex. A finite set has trivial translation stabilizer. Summing over shapes gives the displayed formula. On a positive shape event the inside tree is independently uniform, and the exit edge is uniform over cut edges before translation, by independent exchange/replacement.

The lists A_k can be generated by considering k-cell connected sets within [0,k−1]² with coordinate minima zero (every pair in a connected set joins by a path ≤k−1). Connectivity implies at least k−1 adjacent pairs, so l=4k−2(#adjacent pairs)≤2k+2. The whole-plane potential kernel a for the combinatorial Laplacian satisfies a(0)=0, a(1,0)=1/4 and
\[
 a(j,j)=\frac1\pi\sum_{i=1}^j(2i-1)^{-1}.
\]
(The torus integral and harmonicity are already derived in prior K268. The transfer-current entry U((x,y),(u,v))=a(y−u)−a(x−u)−a(y−v)+a(x−v).) Every value a(m,n) is constructed by symmetry and the discrete recurrence: for gap d=m−n=1, a(n+1,n)=2a(n,n)−a(n,n−1) from diagonal harmonicity, starting a(1,0). For gap d≥2, first compute n=0 by harmonicity at (m−1,0), using reflection in the second coordinate; then increase n in that gap via a(m,n)=4a(m−1,n)−a(m−2,n)−a(m−1,n−1)−a(m−1,n+1). The term a(m−1,n−1) has same gap and smaller n; all others have smaller gap. This computes all affine rational combinations of 1 and t. A determinant of order ≤l−1≤2k+1 yields exact rational polynomial, as claimed. This is a computable expression (not an efficient enumeration claim). Existing first two exact masses 8t²−16t³, and 27/8−54t+282t²−576t³+384t⁴ remain valid.

## 2. Exact relation to unicycle law

This uses no new scaling statement. For connected, co-connected S, the finite lattice edge cut ∂S is a bond (minimal nonempty cut). Its dual edges form a finite even-degree graph (round each square the number of in/out transitions is even). Any simple dual cycle in this graph disconnects the primal lattice; minimality forces that single cycle to exhaust the cut, so it is a simple polygon C. Conversely the site interior/exterior of a simple dual polygon are connected in side adjacency: connect generic interior (or exterior) cell-center points by a path in the polygon interior (or unbounded exterior), perturb to avoid grid vertices, and record consecutive crossed cell edges. Thus positive shape translation classes correspond to dual polygon translation classes with area A=k and length L=l. These identifications apply before the Palm translation to 0. Dual complement of the UST is the full-plane dual UST. Avoiding every cut edge except e is exactly the event C\{e*} lies in the dual tree; the remaining edge e* cannot lie there (would create a cycle). Let w(C) denote the latter probability for any placed polygon; independent of choice by single-edge deletion/addition. By K239 normalization the infinite unicycle translation-class law is \(\mathcal P(C)=8w(C)\), with total mass one; the factor uses square-grid unicycle-to-tree ratio 1/8 per vertex. Thus
\[
 \Pr(K=k,P=l)=\frac{l}{8}\mathcal P(A=k,L=l).
\]
This also verifies normalization directly: summing over k,l gives 1 by Palm one-endedness, so \(\sum_C Lw(C)=1\), equivalently E_𝒫 L=8. The identity is exact, not a finite-box asymptotic. It implies E K=∞ independently by summing probabilities that x has 0 on its ray, using stationarity and the infinite outgoing ray.

## 3. New natural-length joint vague limit: a uniform weighted-net argument

Put κ=5/4, r→∞ (positive real scales), and define an intensity on translation classes of polygons by
\[
 \eta_r=r^2\sum_{C}w(C)\delta_{(A(C)/r^2,L(C)/r^\kappa)}.
\]
We prove joint vague convergence on a>0, y≥0, not just the area marginal. Specifically the limit is
\[
 \eta(da,dy)=c_0 a^{-2}\,da\;\text{Law}(a^{\kappa/2}Z)(dy),
 \quad c_0=1/(4\pi),\quad Z\sim\rho,
\]
where ρ is an exact probability on (0,∞) and its mean m₁ is finite and positive. The limiting scaled length in a joint limit with an unparametrized simple loop is a fixed lattice conversion constant times its 5/4-dimensional Minkowski content. This is the missing natural-length convergence. We give the argument rather than assuming it from convergence of unparametrized loops.

**External inputs, all exact primary references.** (i) Barlow–Croydon–Kumagai, arXiv:1407.5162, Prop. 2.9 (2.13–2.15) and Prop. 2.8. (ii) Benoist–Dumaz–Werner, *Near-critical spanning forests and renormalization*, arXiv:1503.08093, Prop. 13, p. 26, establishes whole-plane UST finite subtrees at deterministic point approximations converge in law with natural parametrization. Their §2.3 measures discrete length by δ^{1/4}/ι times Euclidean length, i.e. ι^{-1} r^{-κ} times number of edges; denote the same positive constant ι here. The theorem makes the natural parametrization of each finite-net path its 5/4 Minkowski-content length. Their related §4.1 Lemma 8 and proof of Prop. 3 concern a specific dual cycle upon deleting a length-sampled edge of a fixed UST branch; credit that closely related prior result, not a new natural-parametrization theorem. Our extension below handles the complete localized polygon intensity using K239's uniform L² density rather than a particular cut-edge law. (iii) Kassel–Kenyon arXiv:1211.6974 Theorem 20, Cor. 22 and Lemma 12: unparametrized area-squared-tilted loop scaling, simple positive-area loops locally absolutely continuous to SLE₂. Standard SLE₂ Minkowski content is finite and atomless on compact naturally parametrized subarcs (Lawler–Rezaei); by the local absolute continuity the same holds on all compact local arcs of these simple loops. Cover a nonconstant compact loop by finitely many local arcs inside countably many chart pairs; content on each finite subarc is additive and gives an atomless finite measure on the curve. Agreement on overlaps follows from content being trace-defined; one can partition into finitely many arcs whose intersections are endpoints of zero measure, with separated compact trimmed subarcs to justify additivity. Denote this natural measure by m_γ. No convergence of lengths of the full lattice loop is assumed.

**Reviewed K239 inputs.** For unweighted polygon mass w, the weighted diameter-shell lemma gives for p≥0 (p=0 by first part):
\[
 \sum_{d\le D(C)<2d} w(C)L(C)^p \le C_p d^{\kappa p-2}.
\]
In its proof, for all missing nearest-neighbor edges e of the ordinary infinite UST T whose fundamental cycles C_e lie in a box of radius b r and have diameter ≥a r, define Z_r(T)=Σ_e 1/L(C_e). For any fixed b,a>0, \(\sup_r E[Z_r^2]<∞\), by the already reviewed exact coupled primal/dual net counting in K239. The same proof there gives this for any fixed positive diameter-to-box ratio. Area marginal scaling and exact c₀ from K239 §Integrated tail. The proof of K239's unparametrized vague convergence extends unchanged to any bounded continuous test of the rescaled *positioned loop trace* with continuous cutoffs on area away from zero, bounded diameter and bounded centroid location: compare central patterns with a large fixed smooth disk via its determinant comparison, divide test by scaled area², use Kassel–Kenyon convergence and the area² normalization, then enlarge disk. The geometric area and centroid continuity at a positive-area simple limiting loop is exactly K239's winding-indicator argument. This supplies unique marginal contour measures on all such compact-scale localizations, not yet the length coordinate.

Fix such a nonnegative continuous cutoff h of the scaled positioned loop, with 0≤h≤const, supported on A/r²≥a₀>0 and D/r≤b₀, centroid in a fixed compact region. All counted cycles are contained in B(b r) and have diameter ≥a r for fixed b,a (area ≤diam²). On pairs (T,e) put **finite measure**
\[
 d\mathfrak M_r(T,e)=d\Pr_{UST}(T)\, \frac{h(C_e/r)}{L(C_e)}
 \mathbf1_{e\notin T}.
\]
The marginal on each positioned C/r is exactly w(C) h(C/r), by the deletion identity: for each edge e of C, the event that C\e is contained in T implies e absent and fundamental cycle C; the L choices weighted by 1/L yield w(C). The T marginal has density at most const Z_r. If its mass tends to zero, convergence of bounded joint tests is trivial, and first moment contributions can be controlled by the uniform second moment of normalized cycle length from the shell lemma on this fixed localization (Cauchy–Schwarz). Otherwise normalize by its mass, which tends to a positive constant by contour marginal convergence. Call the resulting probability Q_r. Its T density has uniformly bounded L² norm under the original UST law. Therefore any event of ordinary tree probability ε has Q_r probability at most C√ε. Finite-net path laws under Q_r are tight; all their weak limit marginals are absolutely continuous with L² bound w.r.t. the ordinary limiting finite-net laws, since |E_Q f|≤C (E_P |f|²)^1/2 passes to the limit for bounded continuous f, then to all measurable f by density. In particular the natural parametrization property of every deterministic finite-net path persists in every subsequential Q limit. This use of bounded density requires no limiting law of the T marginal itself.

**Deterministic nets and projection in a tree.** For each j choose K_j→∞ so rapidly that c exp(-c K_j^{1/16})≤2^{-8j}; pick B₀>b a fixed disk radius containing all counted polygons. Apply BCK Prop. 2.9 with k=K_j and lattice r_j=2 B₀ r exp(-K_j^{1/32}), so R_1=2 B₀ r, R_2=r_j exp(K_j^{1/16}). Choose a deterministic finite set of macroscopic net locations D_j with scaled spacing smaller than r_j/(36K_j²r), covering the ball of radius 6 R_2/r; rounding its points to the lattice gives the required cover for all sufficiently large r (fixed j). Include all previous net points so sets nested; extra points cannot hurt. Let H_{j,r} be the subtree spanned by rounded D_j in the infinite UST T. The BCK good event ensures simultaneously every x in B(B₀r) has a net vertex within graph distance at most 4 r_j^κ/K_j^{1/4} and one (not necessarily the same) within diameter metric 2r_j/K_j. Its ordinary failure probability ≤2^{-8j}. The unique projection π_H(x) of x onto the subtree H is the same first intersection on the path to *any* H vertex, so both estimates apply to that one projection, even if the chosen net vertices differ. In particular the unique path from x to π_H(x) has length ≤ε_j r^κ, diameter ≤d_j r, with deterministic ε_j,d_j→0. Every e considered under Q_r has endpoints x_r,y_r in this central box separated by a single lattice edge. Its fundamental tree path P_r=[x_r,y_r] (exclude e) intersects H_{j,r} in at most one subpath. If projections differ, this intersection is exactly P'_jr=[π_H(x_r),π_H(y_r)]; the two omitted original-path tails have combined length ≤2ε_j r^κ, and are contained within d_j r+1 of the midpoint of e. If projections coincide, the original path has length ≤2ε_j r^κ (or entirely meets H in one point), and both tails likewise confined. For sufficiently large j with 2d_j smaller than the fixed lower diameter of the loop, projections necessarily differ on the good event. Each retained P'_jr lies along some full tree path between two of the finitely many net vertices (in the finite span, extend endpoints toward leaves unless already leaves). Encode that pair and the two selected normalized length parameters on the naturally parametrized net path. This is independent of how they were selected by the loop.

**Pass to the limit.** Fix any sequence r_n→∞. Under Q_r joint data are tight: unparametrized C/r and scaled missing-edge midpoint p_r (bounded by localization); Y_r=L/r^κ (second moment bounded by weighted shell and translations in the fixed central region); for each j all naturally parametrized net paths, the selected pair and interval endpoints with length bounded by net-path lengths, and the BCK good flag. On bad flags a default empty path representation is permitted. For countably many j use product tightness and a diagonal subsequence, then Skorokhod on this countable product of separable metric spaces. Net-path convergence includes their total natural times and uniform parametrized curves with constant extension at terminal time (BDW Prop.13). Each limit net path a.s. has its 5/4 Minkowski-content natural parametrization by the bounded density argument. Good flags are eventually constant for each j under this coupling. Their limiting failure probabilities are summable, since under Q_r they are ≤C·2^{-4j}; Borel–Cantelli implies all sufficiently large j good a.s. The loop marginal limit γ is a nonconstant simple loop, with p∈γ the limit of p_r. On a fixed eventual good j the retained path limit Γ_j is an oriented subarc of a limiting net path, with its natural measure equal to ι^{-1} times the limit of the scaled number of retained lattice edges. Indeed time endpoints converge, the path uniform convergence and simplicity ensure that subarc property; even a zero interval has zero content. By Hausdorff containment it is a subset of γ, and because the only omitted tails and closing edge lie within d_j+o(1) of p_r, Γ_j contains every point of γ at distance >d_j from p. The total scaled number Y of loop edges differs from ι·m_γ(Γ_j) by at most 2ε_j (closing edge contributes o(1)). Since m_γ is finite and atomless and p belongs to γ,
\[
 m_γ(γ\setminus Γ_j)\le m_γ(\gamma\cap B(p,2d_j))\longrightarrow0.
\]
It follows that every joint subsequential limit obeys **Y=ι m_γ(γ)** a.s. This is a deterministic measurable functional of the unparametrized loop trace, independent of the added tree/net coupling. The contour marginal is unique; hence the local joint law is unique. Subsequence compactness proves convergence of the entire localized intensity including Y. The argument avoids both a moving-slit natural LERW theorem and the unproved assertion that unparametrized curve convergence alone implies length convergence.

For completeness, the same comparison proves uniqueness even without assuming from local absolute continuity a priori a global finite content measure for the whole loop. Include in the joint tight data the positive measures λ_r=r^{-κ}Σ_{edge e' of C} δ_{midpoint(e')/r}, which have bounded support and tight total mass Y_r. Their weak limit λ has mass Y. On each eventual good j, the measure λ'_{j,r} restricted to the retained subpath differs from λ_r by a positive omitted measure with mass ≤2ε_j+o(1) (including the closing edge). By convergence in natural parametrization of the net path and its selected time interval, the weak limit λ_j of λ'_{j,r} is precisely ι times the pushforward of natural time on Γ_j, i.e. its trace-defined finite atomless content measure. Positivity and the mass bound persist under weak convergence: λ−λ_j is positive of mass ≤2ε_j. Thus λ_j→λ in total variation, making λ atomless (the singleton masses of every λ_j vanish). For each compact subarc of γ avoiding p, all sufficiently large good Γ_j contain that subarc; by the trace-defined content measure on the net path, λ restricts to its content multiplied by ι. This is enough for unique determination even if the deleted-edge points vary between different subsequential laws: for a fixed γ and any possible λ,λ' with corresponding p,p', both agree with the same trace-defined content on every compact subarc avoiding {p,p'} and both give zero mass to those two points. Such arcs exhaust the complement of the two points in the simple closed curve, so λ=λ'. This argument proves uniqueness of the limiting conditional length measure over γ via any regular conditional distribution of the tight joint data, and makes the trace-defined length identification independent of the chosen root, without a separate global content assumption.

Now let ψ≥0 be compact continuous with integral one, apply the preceding localization and test a bounded continuous function of (A/r²,L/r^κ) supported on a=A/r² in [a₀,b₀], with factor ψ(centroid/r) and a continuous diameter cutoff ≤B r. Uniform translation Riemann sums r^{-2}Σ_z ψ((centroid+z)/r)→1 identify the positioned mass with η_r. The large-diameter error for a bounded test is O(B^{-2}) by the shell lemma; with one factor Y it is O(B^{κ-2}), since κ<2. To make all needed moment passages explicit, local diameter cutoff gives uniform second moments after placing polygons and scaling, and the large-diameter tail just bounded is uniform for first moment. Therefore the joint limit exists on a>0 and has convergence against bounded continuous a-compact tests and first moment in y. The area marginal is K239's c₀ a^{-2} da. Scaling exactly gives
\[
 \eta_r\bigl\{(t a,t^{\kappa/2}y):(a,y)\in E\bigr\}= t^{-1}\eta_{\sqrt t r}(E),
\]
hence the same relation in the unique limiting measure η. In coordinates (a,z=y/a^{κ/2}), dilation affects only a and the measure has factor a^{-2} da: for each Borel z set, multiply the resulting a measure by a, take log a, and use uniqueness of locally finite translation-invariant (Haar) measure; the dependence on z is a finite measure with total c₀ obtained by integrating a∈[1,2]. Thus η has the stated product decomposition. ρ is supported on positive z since the limiting simple nondegenerate local-SLE arcs have positive content (alternatively use K239 lower-length bound). Its first moment m₁ is finite from the uniform first moment on a∈[1,2], positive from support. For example the constant is exactly
\[
 m_1 = 8\pi \int_{1\le a\le2} a^{-5/8}y\,\eta(da,dy).
\]
No number or closed elementary value of m₁ is asserted.

## 4. Exact-area conditional weak limit via K239 Fourier smoothing

Keep K239's positioned measure ν=χ₀ μ (polygon encloses 0), so ν(A=j)=j·𝒫(A=j)/8 and for any function of length the analogous relation holds. With k integer, R=√k and Y=L/R^κ, fix T≥0 and consider
\[
 Q_k(T,j):=k\nu[\exp(-TY)\mathbf1_{A=j}].
\]
We claim
\[
 Q_k(T,k)\longrightarrow c_0\int e^{-Tz}\rho(dz).
\]
Use K239 §local Fourier and §matching lower scale. For central E={χ₀=1,m(C)≤BR} use finite comparison box of radius M=λBR with fixed B large, λ large. Its local Fourier transform with Laplace weight e^{-TY}, after inserting the same smooth f(A/k) identically one near 1, obeys for each q₁>2 a bound C_{B,λ,T,q₁}(1+|u|)^{-q₁} on |u|≤πk, by K239's reviewed conditional independent-block product argument. That proof uses arbitrary finite T≥1; for 0<T<1 the same bound follows with T replaced by 1 in the upper estimates, and T=0 already proved. Fourier inversion and |exp(-iuj/k)−exp(-iu)|≤|u||j-k|/k give a Lipschitz bound for the central finite Q coefficient. Transfer positive area-point masses under determinant comparison (ratio 1+O(λ^{-2})), not the signed transform; since e^{-TY}≤1 and K239 pointbounds hold for weight 1, its discrepancy ≤C λ^{-2}. Outer shells in infinite Q have tail ≤C B^{-δ} uniformly j/k near one by those same pointbounds. Therefore averaging j=k,…,floor((1+ε)k) gives
\[
 \left|Q_k(T,k)-\frac1{\lfloor\varepsilon k\rfloor+1}\sum_{j=k}^{\lfloor(1+\varepsilon)k\rfloor}Q_k(T,j)\right|
 \le C B^{-\delta}+C\lambda^{-2}+C_{B,\lambda,T}\varepsilon.
\]
On the other hand, the **new** joint intensity limit (§3) gives
\[
 \sum_{k\le j\le(1+\varepsilon)k}\nu[e^{-TY}\mathbf1_{A=j}]
 \to c_0\int_1^{1+\varepsilon} a^{-1}\int e^{-T a^{5/8} z}\rho(dz)\,da.
\]
Endpoint atom issues vanish since η has continuous a marginal. Multiply by k/(floor(εk)+1) for the average. First k→∞, then take B and λ large, then ε small. The last integral divided by ε converges by bounded continuity to c₀ times the Laplace transform of ρ. This proves the claim. Divide by Q_k(0,k)→c₀, giving convergence of conditional Laplace transforms for every T≥0; the continuity theorem gives
\[
 \mathcal P(L/k^{5/8}\in\cdot\mid A=k)\Rightarrow\rho.
\]

## 5. Uniform integrability at exact area (first moment)

It remains to control the mean, not just weak convergence. K239 already proves kν[Y 1_{A=k,m>BR}]≤C B^{-δ}, uniformly in k. For fixed central B prove the additional estimate
\[
 k\nu[Y^2\mathbf1_{A=k,m\le BR}]\le C_B.
\]
Here is the required extension of K239 local Fourier. In the same fixed finite comparison M=λ₀BR, the perimeter weight Y=Y₀+Σ_i Y_i is a sum of nonnegative block weights and an outside weight Y₀ measurable given the skeleton. Expand its square into products Y₀², 2Y₀Y_i, Y_i² and 2Y_iY_j. On a good skeleton with n qualifying independent blocks, the Fourier frequency analysis of K239 gives strict contraction factor ρ₀<1 for each untouched qualifying block. Each square term touches **at most two blocks**, so the absolute value of its conditional weighted Fourier expectation is bounded by ρ₀^{max(n−2,0)} times its nonnegative unweighted conditional moment. Sum all terms: the resulting bound is at most ρ₀^{max(n−2,0)} E[Y²|skeleton]. This exact step accounts for coincident block indices and needs no assumption on dependence of a block's volume and perimeter. Integrating good skeletons uses the uniform second moment. The contribution of bad skeletons in E∩W_R (where the cutoff g is supported) is bounded by Cauchy–Schwarz, using fourth moment of Y and the reviewed K239 exponentially small qualification failure. The needed unconditional central fourth moment under σ_V follows from the reviewed diameter shell lemma exactly as its stated arbitrary fixed positive moment extension (D/R and M/R fixed). The remaining high Fourier v contribution is controlled by rapid decay of the cutoff and finite second moment, exactly as K239. Thus the central transform with Y² has arbitrary power decay C_{B,q₁}(1+|u|)^{-q₁}. Lattice inversion yields the claimed second-moment area-point bound on the central event, and transfer *positive* coefficients to the infinite measure yields the displayed bound. No estimate with p≥8/5 over all exterior diameter shells is used.

Divide these bounds by kν(A=k), bounded below. For every fixed B,
\[
 \limsup_k \mathcal E[Y\mathbf1_{Y>J}\mid A=k]
 \le CB^{-\delta}+C_B/J.
\]
Choose B large and then J large. This proves conditional uniform integrability (finitely many small k are harmless). In combination with the new weak limit (§4), it yields
\[
 \mathcal E[L\mid A=k]\sim m_1 k^{5/8}.
\]
This is stronger than K239's current two-sided order, and supplies the natural-length first moment needed in K268. It does not assert all-positive-moment convergence.

## 6. Complete bush asymptotic candidate

From §2 exactly,
\[
 \Pr(K=k)=\tfrac18\mathcal P(A=k)\mathcal E[L\mid A=k].
\]
Use K239's internally reviewed sharp area mass \(\mathcal P(A=k)\sim2/(\pi k^2)\) and the new proved mean limit (§5), giving
\[
 \boxed{\Pr(K=k)\sim \frac{m_1}{4\pi}k^{-11/8}.}
\]
Since m₁>0, summing the regularly decaying sequence and comparing with \(\int_k^\infty x^{-11/8}dx\) gives
\[
 \boxed{\Pr(K\ge k)\sim \frac{2m_1}{3\pi}k^{-3/8}.}
\]
For s≥0 this gives E K^s finite precisely when s<3/8, including divergence at equality by the positive harmonic series. Finally conditional on K=k the Y=L/k^{5/8} law equals the 𝒫-law conditional on A=k weighted by Y and normalized by E Y. By weak convergence plus first-moment uniform integrability, integrals of Y times any bounded continuous function converge. Hence
\[
 \mathrm{Law}(P/k^{5/8}\mid K=k)\Rightarrow x\rho(dx)/m_1.
\]
It is not established here that every moment of this size-biased limiting law is finite or that all conditional moments converge; this stronger statement was explicitly removed from the old K239 and must not be reinstated. The exact constant is expressed via the universal loop-content measure (§3), not an elementary formula.

The entire exact finite law (§§1–2) is independent of K239's principal scaling candidate. The asymptotic proof is now a written candidate using its reviewed inputs, BDW/BCK primary theorems and the new uniform weighted-net/natural-length convergence. No additional assumption of natural-length conditional convergence. Independent adversarial review passed; specialist validation pending; no new Lean principal theorem. AI-assisted research and written mathematical review must remain clearly labeled.

## 7. Prior art / scope

The source's exact finite-lattice law is a direct application of transfer current and a Palm/dual-polygon count; credit the classical tools and do not claim the mechanism itself novel. The exact K239 area law and Fourier smoothing are current candidates, not published consensus. Benoist–Dumaz–Werner §4.1 Lemma 8 and proof of Prop. 3 prove a closely related natural-length convergence for the special dual cycle of an edge chosen by natural length on a fixed branch; that prior result does NOT alone establish joint natural-length intensity and exact area conditioning used here. Our argument extends it via a bounded-L² density under the full ordinary infinite UST, all-scale weighted net projection, and pointwise Fourier interpolation/central second moment. See the separate primary-source prior-art audit; no exhaustive novelty guarantee.

Specific current primary update: Li–Liu–Shiraishi, *Tail exponents of the three-dimensional uniform spanning tree and Abelian sandpile*, arXiv:2605.19419, Table 1 and Remark 3.6 (https://arxiv.org/pdf/2605.19419#page=12), explicitly proves/discusses the corresponding 2D leading past exponents 3/4 extrinsic, 3/5 intrinsic, 3/8 volume. Thus 3/8 alone is not new (already predicted by Hutchcroft in February 2025). This prior work does not give the 2D pointwise mass equivalent, equivalent tail positive coefficient, or exact-area conditional perimeter law proposed here. See K268_prior_art.md for the separate prior-art audit including BDW Proposition 13, Lemma 8 and proof of Proposition 3. No matching exact equivalent theorem was found in targeted primary searches; no exhaustive priority claim.
