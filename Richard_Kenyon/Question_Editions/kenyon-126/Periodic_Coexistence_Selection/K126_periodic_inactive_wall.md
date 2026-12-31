# K126 — exact random shift for periodically weighted boxed five-vertex paths throughout the inactive-wall regime

Primary question: Kenyon–Prause, *The genus-zero five-vertex model*, arXiv:2101.04195v3, §5 question 1, asks about limiting randomness in the coexistence region, using boxed plane partitions as an example. Their weights are r_{x,y}=α_x β_y, with α and β positive periodic and all products below one (or, in a separate regime, above one). Here we prove actual macroscopic randomness for the exact microscopic free-endpoint boxed model with **arbitrary small-r periodic weights**, under an explicit inactive-cap criterion expressed through finite transfer matrices and periodic Bernoulli last passage. The weighted shape is characterized by a deterministic homogenized function; a closed elementary formula is not asserted. This extends the supplied K126 homogeneous result, without claiming the general active-wall or arbitrary-domain question is fully solved. The earlier endpoint-fugacity and critical stationary-wall results remain separate.

## 1. Definitions and theorem

Let α_x, β_y be positive periodic lists and r_{x,y}=α_x β_y∈(0,1). Let P be a common period of both lists. Consider integer positive A,B,M and M labeled vertex-disjoint paths from (A+k,k) to (k,B+k), k=1,…,M, consisting of A west and B north steps each. In the hexagonal vertex region swept by these paths, an empty vertex v has weight 1−r_v², an interior straight vertex weight one, and each interior turn weight r_v. The two endpoint directions are free; the endpoints have no turn charge. This is exactly the free-endpoint convention of K126, now with the primary source's staggered empty and turn weights. Fixed endpoint factors would give a different model unless expressly included.

Let A_n/n→a>0, B_n/n→b>0, M_n/n→c>0. Fix A_n and B_n residue classes modulo P (or work separately along each of the finitely many residue subsequences). We define deterministic axis speeds U_x,U_y below, and a deterministic continuous homogeneous bulk shape R on the closed positive quadrant. Write

    G(x,y) = max {
      max_{0≤z≤x} [ U_x z + R(x−z,y) ],
      max_{0≤z≤y} [ U_y z + R(x,y−z) ]
    }.

Then if c>G(a,b), the entire rescaled physical height converges in law uniformly on its limiting hexagon to a one-parameter family H_J, where

    J ~ Uniform[0,c−G(a,b)].

The limiting height is obtained by the level projection specified in §7: on the interior, clip to its two obstacle heights and solve h≤J+G(x−h,y−h). In particular the limit is genuinely random, with different J distinguished by the diagonal contact with the blue/purple upper obstacle. This includes every sufficiently tall boxed aspect ratio for every fixed periodic weight system and, independently, every fixed positive boxed aspect ratio if all r's are sufficiently small by a common scaling. The case c≤G(a,b) is not covered by the theorem.

## 2. Exact array and weight factorization

Unshift the kth path by (k,k), so that it goes from (A,0) to (0,B). Let λ_j(k) be its cumulative west-step count by the end of its west-run on row j−1, before its jth north step. The nonintersection condition is exactly weak path order in these unshifted coordinates. The original level-array construction gives

    F(i,j)=#{k: λ_j(k)≥ A+1−i},  1≤i≤A, 1≤j≤B,

a weakly increasing integer array 0≤F≤M. The counted labels form the initial segment 1,…,F(i,j); the construction is a bijection. Set values on the preceding axes to zero, and write m(i,j)=max(F(i−1,j),F(i,j−1)). Let J=F(1,1).

An interior W-to-N turn (birth) occurs at (i+k−1,j+k−1) exactly when m(i,j)<k≤F(i,j). Indeed both preceding cells being below k says that the path's west-run newly reaches its final width at that cell. Thus the total births at a cell are the increment F−m. A distinct empty vertex is

    e(i,j)=(i+F(i,j), j+F(i,j)).

To verify emptiness, fix d=i−j. A path k≤F(i,j) crosses diagonal d at an unshifted coordinate ≤(i−1,j−1), since its west-run on row j−1 reaches at least the specified width, and along its path x−y decreases one unit per step. After translation, this crossing is strictly below e in both coordinates. A path k>F crosses at an unshifted coordinate ≥(i,j), since it has not reached that width before its jth north edge, and after translation crosses strictly above e. Two cells on distinct diagonals give distinct empties; on the same diagonal monotonicity of F makes their e coordinates strictly increasing. At diagonal d, the unshifted vertices have x-coordinate range l=max(0,d) through u=min(A,B+d). Physical vertices of the box have x range l+1 through u+M, thus u−l+M vertices. Each of the M paths crosses once. The number of cells on diagonal d is u−l; all empties have therefore been exhausted by this injection, including zero-cell extremal diagonals.

Pairing the two kinds of turns along vertical and horizontal runs gives the following pathwise identities. For a vertical run, the birth and death share the x coordinate; only initial north and final north runs have an unpaired contribution. For a horizontal run, the corresponding pairing uses y. Consequently

    ∏death α_x / ∏birth α_x = α_{A+k}^{1_firstN} / α_k^{1_lastN},
    ∏death β_y / ∏birth β_y = β_{B+k}^{1_lastW} / β_k^{1_firstW}.

Rewriting all first-direction indicators relative to first N and all last-direction indicators relative to last W gives one deterministic factor ∏_{k=1}^M α_{A+k}β_{B+k}, then a divisor r_{A+k,k} for each first W and r_{k,B+k} for each last N. Those label sets are precisely k≤F(A,1) and k≤F(1,B), respectively. It follows that the exact configuration weight, divided by that positive deterministic factor, is

    W(F) =
      [∏_{i,j} ∏_{k=m(i,j)+1}^{F(i,j)} r_{i+k−1,j+k−1}²]
      [∏_{i,j}(1−r_{i+F(i,j),j+F(i,j)}²)]
      / [ ∏_{k≤F(A,1)} r_{A+k,k} · ∏_{k≤F(1,B)}r_{k,B+k} ].

In particular the axis divisors telescope when distributed over the consecutive axis increments. Let p_ij(k)=r_{i+k−1,j+k−1}². For each nonorigin cell the exact local factor can be written

    (∏_{k=m+1}^{F} b_ij(k)) (1−p_ij(F+1)),

where b=p in the bulk i,j>1, b_{i,1}(k)=p_{i,1}(k)/r_{A+k,k} for i>1, and b_{1,j}(k)=p_{1,j}(k)/r_{k,B+k} for j>1. At the origin its factor equals

    (1−r_{J+1,J+1}²) ∏_{k=1}^J λ_k,
    λ_k= α_k β_k/(α_{A+k} β_{B+k}).

This holds without requiring A or B to be multiples of P. In particular ∏_{k=1}^P λ_k=1 exactly. At every axis cell the product of b over a full period of k equals γ=∏_{k=1}^P α_kβ_k<1, independently of i,j,A,B. The bulk full-period product equals γ². Replacing F by F+P shifts each nonorigin success interval and terminal phase by P and leaves the origin factor unchanged. Hence W(F+P)=W(F) whenever both arrays are legal. This microscopic orbit identity is exact, including arbitrary box residues.

## 3. Orbit decomposition and unbounded representative law

Write J0=J mod P, 0≤J0<P, and L=F−J. Each admissible pair (J0,L) has

    N(L,J0) = max(0, 1+floor((M−J0−L(A,B))/P))

admissible shifts J=J0+ℓP. Under the original boxed law, conditional on (J0,L), they are exactly uniform. The representative F=J0+L takes its origin J0 and is otherwise irrestricted apart from monotonicity, with the box reintroduced by the factor N.

For each J0 consider the unbounded law (no cap) on F with that origin and with the exact weight W just derived, suitably normalized. This normalization is finite: on every bulk cell, b=p and the conditional weights given previous heights sum to one, since the probability of forever succeeding in the periodic Bernoulli sequence is zero. Summing over bulk cells in reverse topological order therefore leaves just the two independent unbounded axis partition functions times the origin factor. Those partition functions are finite since their consecutive-increment full-period factor γ is strictly less than one. Conditional on the two axis arrays, the bulk heights can be sampled by successive independent-uniform first-failure draws: the increment t at a cell with input height m has probability

    [∏_{k=m+1}^{m+t}p_ij(k)] (1−p_ij(m+t+1)), t≥0.

The nonorigin axis law and its large-size asymptotics are handled next. The finite origin factors and possible J0 mixing weights, including their normalization dependence on A,B, will not affect the theorem, since all relevant convergence is uniform over the finitely many J0.

## 4. Axis speeds by finite positive transfer matrices

For the first horizontal axis define a P-state transfer matrix K_i(θ), where current state h mod P and next state h+t mod P. Its entry is the sum over all increments t≥0 of the stated exact axis cell weight, multiplied by exp(θt), for which the states match. The starting residue is J0, the cell index i runs from 2 to A, and the endpoint residue A mod P is fixed. For fixed two states, write t=d+ℓP with 0≤d<P. Each entry is of the form

    positive_residue_coefficient · exp(θd) / (1−γ exp(θP)).

Every entry is strictly positive and analytic for θ in a neighborhood of zero; K_{i+P}=K_i. Define ρ_x(θ) as the Perron eigenvalue of their P-step product over any complete cycle, and set

    U_x = (1/P) (d/dθ) log ρ_x(θ) at θ=0.

The order of factors uses the natural right multiplication of transition matrices; starting-point cyclic permutations have the same Perron radius (the nonzero spectra of AB and BA agree). The analogous vertical matrices give U_y, with B mod P fixed. Both speeds are finite and independent of J0; dependence on the terminal residue is retained, not silently assumed absent. Positivity and simple Perron eigenvalue give analytic logρ by the finite-dimensional implicit function theorem.

For rigor in a long finite axis with free terminal state, under the normalized product weight, the moment-generating function of the sum of the first s increments is the ratio of a tilted prefix product and original suffix product to the original full product. For every suffix length, the original suffix product applied to the all-ones vector has components comparable by a fixed constant independent of the length, since all possible first matrices are positive and there are finitely many phases. The original and θ-tilted prefix partition sums for a fixed initial state are within fixed multiplicative constants of ρ_x(0)^{s/P} and ρ_x(θ)^{s/P}, respectively: group full period products, compare the all-ones vector with their positive Perron eigenvectors, and absorb the bounded remainder products into constants. Thus the moment-generating function of the prefix sum is bounded by C_θ exp(s[logρ_x(θ)−logρ_x(0)]/P), with C_θ independent of s and the full length. Taylor expansion at zero and a sufficiently small fixed positive or negative θ give an exp(−κn) bound for deviations greater than εn from U_x s for any s up to A_n, uniformly. A union bound gives the uniform axis law of large numbers, with exponential error bounds at fixed tolerance. The same holds for the other axis independently. All starting phase choices are finite, so the asserted uniformity in J0 follows.

## 5. Bulk first-failure recursion equals inverse strict-chain Bernoulli last passage

To implement the bulk draw, use independent Bernoulli variables B_{x,y} on physical integer sites with success probabilities r_{x,y}², independent of the two axis arrays. At a bulk cell i,j with input m, query B_{i+k−1,j+k−1} sequentially for k=m+1,m+2,… until the first failure and set F to the preceding height. Distinct array diagonals i−j query disjoint physical diagonals. On a fixed diagonal the next cell (i+1,j+1) has m at least the preceding output F, so its first physical query is strictly beyond the preceding terminal failed site in both coordinates. (The same holds for nonconsecutive cells by monotonicity.) Thus actual draws never reuse physical Bernoulli sites. The exact independent conditional bulk recursion in §3 is realized.

For deterministic fixed Bernoulli variables, let φ_ij(m) be the height immediately before the first failed query after m. This function of m is nondecreasing. Hence F(i,j)=φ_ij(max(F(i−1,j),F(i,j−1))) is the maximum over axis exits of compositions of these maps along up-right bulk routes. In particular the contribution from a single source of height h0 at its entry into the bulk is h0 plus an inverse strict-chain last passage on the translated physical rectangle. This statement concerns deterministic maxima, so hypothetical routes may use overlapping queries without compromising the actual independent conditional law.

Define D(u,v) as the maximum size of a chain of successful Bernoulli sites with both coordinates strictly increasing in a u by v physical rectangle. D is zero on its zero-width and zero-height boundaries. Its exact dynamic recursion is

    D(u,v)=max(D(u−1,v), D(u,v−1), D(u−1,v−1)+B_{u,v}).

For a single-source rectangle of i by j array cells, translate the physical origin by the starting cell and h0 so its first query corresponds to B_{1,1}. Its relative height at (i,j) is

    R_discrete(i,j) = max{ℓ≥0: D(i+ℓ−1,j+ℓ−1)≥ℓ}.

Indeed, for ℓ≥1 expand the D recursion: the first two branches express the predecessor array events F(i−1,j)≥ℓ and F(i,j−1)≥ℓ; the third expresses B_{i+ℓ−1,j+ℓ−1}=1 and F(i,j)≥ℓ−1. These are exactly the first-failure recursion events. The zero-size predecessor corresponds to an impossible positive ℓ chain by counting coordinate rows or columns, so the boundary agrees as well. Increasing both dimensions by one raises D by at most one, because a point in the new final row and a distinct point in the new final column are incomparable; any chain uses at most one newly added site. Thus D(i+ℓ−1,j+ℓ−1)−ℓ is nonincreasing and the ℓ events are nested. Finiteness follows, for example, from the tail bound below. This gives exact inversion and keeps the lattice phase correct: translating the source shifts the periodic indices but does not change the Bernoulli parameter system except for its finite phase.

## 6. Deterministic bulk and residual shapes, with exponential concentration at fixed tolerance

There is a deterministic continuous concave homogeneous function d(x,y) for x,y≥0 such that D([nx],[ny])/n→d(x,y). To establish this, start with rational directions and multiply by a common denominator and P, so the rectangle displacement preserves all phases. Strict chains concatenate on successively disjoint rectangles; the independent periodic field is ergodic under any nonzero period-compatible translation. The superadditive ergodic theorem therefore gives a deterministic directional limit (bounded by the smaller coordinate length) and the corresponding expectation limit. Inserting rows or columns increases D by at most their number, giving coordinate Lipschitz extension from rational directions. Expectation superadditivity across rational rectangles, followed by homogeneity and continuity, proves concavity. Changing either phase shifts a rectangle by at most P units using a pair of containing/contained rectangles in the same periodic field, so the same limit holds for all phases. This can also be seen directly from the coordinate Lipschitz bounds on the expectation.

Group the Bernoulli variables in a rectangle by their x+y anti-diagonals. These groups are independent, and changing all of one group changes the optimum chain length by at most one (a chain contains at most one such site). The bounded differences inequality thus gives a probability ≤2 exp(−κ_ε n) of deviations exceeding ε n in rectangles of side length O(n). The expectation limit and a finite scaled mesh with coordinate Lipschitz control give the same concentration about d, uniformly over bounded-window rectangles of all phase types, via a union bound over polynomially many integer endpoints. The shape is strictly positive when both coordinates are positive, using diagonal chains and the minimum Bernoulli parameter >0. Also d(1,1)<1: for k=⌊(1−η)n⌋ the probability of a chain of size k in an n-square is at most binom(n,k)^2 p_max^k, where p_max=max r²<1. Choose η>0 so 2 times binary entropy at η plus (1−η)log p_max is negative. This decays exponentially and forces the claimed strict diagonal bound.

Define

    R(x,y)=max{ℓ≥0: d(x+ℓ,y+ℓ)≥ℓ}.

This maximum is finite, uniformly bounded on compact x,y sets, since coordinate Lipschitzness and d(1,1)<1 give d(x+ℓ,y+ℓ)−ℓ≤x+y−(1−d(1,1))ℓ. The difference is concave in ℓ, positive at ℓ=0 when x,y>0, and eventually negative. Consequently there is a unique positive crossing for strictly positive x,y; strict inequality holds below that crossing and reverses above it. On axes a zero or interval of equality is allowed, which is why the largest root is used. R is monotone and homogeneous, and continuous: at positive x,y use the strict crossing; on axes upper semicontinuity follows by compactness of largest roots and continuity of d, while lower semicontinuity follows by monotonicity and homogeneity when approaching the nonzero axis coordinate from below. At the origin use the displayed uniform bound.

To justify bounded physical windows without presupposing bounded bulk relative height, when i,j≤Cn a chain of length ℓ≥Kn in the inverse formula has probability at most

    binom(i+ℓ−1,ℓ) binom(j+ℓ−1,ℓ) p_max^ℓ ≤ exp(−κℓ)

for sufficiently large K depending on C,p_max. Indeed (log binom(ℓ+Cn,Cn))/ℓ tends uniformly to zero as ℓ/(Cn)→∞, while log p_max<0. Union over ℓ≥Kn and polynomially many starts and rectangles gives an exponential bound. The axis LLN restricts source offsets h0 to bounded windows with the same error at fixed tolerance. This makes the previous uniform d concentration applicable to every candidate single source, even when the source heights are random. (Alternatively use the fixed large K and the nesting of D−ℓ.)

From exact inversion and uniform d concentration, all relative bulk passage values are at most n[R(i/n,j/n)+ε] with probability 1−exp(−κn), including degenerate scaled widths/heights. For this upper bound the strict negativity beyond the largest root gives a uniform margin by compactness and R continuity. For a lower bound when both scaled dimensions are bounded below positively, strict positivity below the unique root likewise gives uniform passage ≥n[R(i/n,j/n)−ε]. These inequalities hold for all bounded-window sources simultaneously; relative off-by-one coordinates contribute o(n) by continuity. 

Return to the full unbounded representative. Use the axis-exit maximum formula of §5. The horizontal axis height at exit z n is J0+U_x z n+o(n) uniformly, independently of bulk. The residual contribution after immediately entering the bulk has dimensions (x−z,y) up to O(1/n); similarly for the vertical axis. The upper bulk estimates give G as an upper bound uniformly. For lower bounds at target x,y>0 bounded away from zero, choose sufficiently good continuum exits with x−z, respectively y−z, bounded below positively: any degenerate maximizing exit is approximated by moving inward, using continuity of R and of the axis linear terms. The uniform interior bulk lower estimate then gives matching G. Hence for all target compacts inside the positive quadrant,

    (F(i,j)−J0)/n → G(i/n,j/n)

uniformly in probability, with exponential fixed-tolerance errors, and especially L(A_n,B_n)/n→G(a,b). G is continuous, nondecreasing and homogeneous: the variational maximum formulas and R continuity give continuity (including closed axes), and monotonicity/homogeneity follow from the corresponding properties of R. Actual F on the input axes is governed by U_x,U_y and need not coincide with the interior extension of G there. This distinction does not obstruct physical height convergence.

## 7. Inactive cap, limiting uniform shift, and physical height

Let c>G(a,b). For each unbounded representative J0, the orbit count N divided by n converges in probability and L¹ to (c−G(a,b))/P, a strictly positive constant, since it is bounded by (M_n/P+1)/n. Reweighting this law by N therefore preserves the residual LLN and convergence of the normalized slack. This statement is uniform over J0. The original finite boxed measure is the mixture of these biased representative laws with positive weights given by their individual normalizations. Because there are only P representatives and all the limiting claims are common across J0, no analysis of these mixing weights is necessary.

By the conditional exact uniformity of the orbit coordinate J=J0+ℓP, J/n converges to uniform [0,c−G(a,b)], while the residual shape converges to deterministic G. This follows directly from Riemann sums for each residual and bounded convergence, or by coupling the finite uniform arithmetic progression with an independent uniform real. In particular the shift and residual shape converge jointly.

The physical height is the scaled level-diagram projection: at (x,y) in the limiting hexagon (vertices (0,0),(a,0),(a+c,c),(a+c,b+c),(c,b+c),(0,b)), let

    l(x,y)=max(0,x−a,y−b),   u(x,y)=min(c,x,y).

For h strictly between these obstacles, the projected array coordinates x−h,y−h lie strictly inside (0,a)×(0,b), and h belongs below the surface iff h≤J+G(x−h,y−h) in the limiting projection, with strict inequalities determining the two open alternatives. This follows from the discrete level-diagram definition (integer rounding costs O(1/n)); on a convergent residual and shift sequence use the interior uniform LLN. The expression h−J−G(x−h,y−h) is continuous for such h and strictly increasing at speed at least one by monotonicity of G. Thus the height is uniquely determined: take the clipping to [l,u] of the threshold between these alternatives, using the lower obstacle if none qualify and upper obstacle if all qualify. This also handles points where the threshold contacts an input axis, by approaching h from smaller values in the strict interior interval. There is no need to identify the boundary value of F with the interior extension. The physical heights have uniform directed Lipschitz bounds from their admissible local height conditions, and the hexagons converge. Therefore uniqueness of every subsequential uniform limit on a dense set of interior points implies convergence in law uniformly on the whole domain, including its fixed boundary trace. The same argument handles deterministic convergent values of J and residual uniformly on compact interior subsets, and thus their joint convergence in distribution.

To see nondegeneracy, choose 0<d<min(a,b,c−G(a,b)). At (d,d) the lower obstacle is 0 and upper obstacle d. Since G(0,0)=0 and G continuous, the limiting height equals d exactly when J≥d: if J≥d every h<d qualifies; if J<d there is a strict gap near h=d. Both alternatives have positive probability for the limiting uniform J. Hence the exact unmodified microscopic model has a macroscopically random limiting surface.

The criterion indeed includes every sufficiently tall box, since G(a,b)<∞. For fixed aspect ratio and weights scaled commonly toward zero, one can also see the inactive criterion directly without solving the PF or Bernoulli shapes: all axis effective b≤ρ and bulk p≤ρ for sufficiently small scaling with ρ→0. The actual unbounded axis factors differ from normalized state-dependent geometric first-failure laws by terminal ratios (1−p)/(1−b) between 1 and (1−ρ)^{-1}. The entire unbounded law can thus be dominated in probability up to a factor (1−ρ)^{-(A+B)} by sequential increments stochastically dominated by iid Geom(ρ). Upper bounding L(A,B) by the maximum along ≤2^{A+B} routes, Chernoff at θ=(1/2)log(1/ρ) gives exp(n[(a+b) log(2(1+√ρ)/(1−ρ))−(c/4)log(1/ρ)+o(1)]) for L(A,B)>cn/2. This tends exponentially to zero for all sufficiently small scaling, proving G(a,b)≤c/2 and the strictly inactive cap.

## 8. Verification and limitations

Independent second written review by the continuum research lane passed the exact factorization, phase factors, PF prefix concentration, non-reuse, strict-chain inversion, deterministic shape, continuous largest root, residual exit formula, and orbit multiplicity. The reviewer explicitly requested the uniform exponential tail truncation included in §6. Independent exact finite enumeration of 494 monotone arrays across seven rectangular sizes with nonconstant rational lists of mismatched periods 3 and 2 reconstructed paths and empty sites and verified exact weight factorization in every case. The accompanying check script is preserved separately; it is finite supporting evidence, not a formal proof of the asymptotic principal theorem.

This answers the actual limiting-randomness question on a substantially enlarged, fully periodic inactive-cap region. It does not classify caps c≤G(a,b), arbitrary microscopic boundary conditions, other domains, or arbitrary nonfactorized weights. The question's broad scope remains partial. No full end-to-end Lean verification or novelty priority is claimed.
