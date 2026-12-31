# K120: polynomial-growth flat substitutions have finitely many compact limit shapes

This extends K120_GENERAL_FLAT_EXPONENTIAL_PHASE_CLASSIFICATION.md to the remaining nonexponential-displacement residues. Sections 1–5 first derive an effective finite list of possible compact filled limits; §6 strengthens this to unique, effectively determinable limit in every blocked polynomial-growth residue. Together with the companion, it gives the full compact-shape cluster classification for this flat-grid model.

**Theorem.** Use the general finite-state decorated oriented-edge flat square-grid substitution model of the companion: a finite nonerasing substitution S, a fixed initial word W, unit lattice steps for all labels, and every S^n(W) interpreted as the positively oriented simple closed unit-edge aggregate boundary. Then the cluster set of diameter-normalized compact filled aggregate shapes up to similarity is either finite or of continuum cardinality, without any exponential growth assumption. More precisely, for any residue with largest surviving endpoint displacement modulus ≤1, after at most a further finite blocking there is either a uniformly bounded family of integer polygons, or an integer d≥1 and an effective compact semialgebraic set Γ of positive diameter such that the boundary polylines, translated to start at zero and divided by m^d, converge in Hausdorff metric to Γ. Every cluster limit of the corresponding filled regions is Γ together with a subset of the finitely many bounded complementary components of Γ. In §6 we prove the subset is unique and effectively determinable, so the entire normalized filled sequence converges in each blocked polynomial residue. Similarity normalization therefore gives only finitely many classes in this case. In the exponential residues the exact compact phase family is the one in the companion.

## 1. Polynomial displacement forces polynomial count

Fix a residue and blocked map T=S^p, substitution count matrix B=M^p restricted to the labels reachable from its initial word W_a. Suppose the endpoint displacement matrix B^m V has polynomial growth (equivalently the maximal surviving spectral radius is ≤1, with the nilpotent case included). By the exact nested prefix expression in §1 of the companion, all vertices of T^m(W_a) lie, relative to its start at zero, in a box of side O((m+1)^b) for a fixed b. This uses the uniform bound on within-word prefix rows, and the sum of m+1 polynomial displacement terms.

A simple closed unit-edge lattice polygon cannot visit the same lattice vertex twice except its last/start vertex. Hence its total boundary length, the number of unit steps, is bounded by the number of integer vertices in that polynomial box, and is polynomial in m. Consequently every label accessible from W_a has polynomial count growth, and every reachable strongly connected component of the nonnegative integer matrix B has spectral radius at most 1. Indeed a reachable irreducible component with ρ>1 would, after a fixed path reaching it, contribute at least cρ^m letters to the boundary counts: compare the all-ones vector below by a positive multiple of its right Perron vector. This contradicts the simple polygon length bound. This step excludes possible exponential cancellations of signed displacements with still exponentially many perimeter steps, using actual simple unit-grid geometry.

Every strongly connected component with a cycle is thus a directed simple cycle with exactly one internal successor occurrence from every letter. To see this, irreducibility implies each internal row sum is at least one. If any internal row sum were >1, for a positive left Perron vector w we would have ρ w·1=w·B_internal 1>w·1, a contradiction. So its internal row sums are exactly one, and strong connectedness makes the functional graph one simple cycle. Other components are singleton vertices without self edge. Block further by a common multiple of lengths of these cycles, and separate the finitely many new residues. Each recurrent state now has exactly one occurrence of itself in its replacement word, with all other children strictly downstream in the component DAG; each nonrecurrent state has no self child and its children are strictly downstream. To verify this after blocking: a path returning to its own component cannot leave and re-enter an SCC, and there is exactly one internal path of the blocked length, returning to the starting state. The reachability restriction in each new residue preserves the property.

Thus in what follows (renaming the blocked substitution T and its matrix B) the matrix is upper triangular after ordering the DAG, with diagonal entries zero or one. The words themselves retain their ordered child occurrences.

## 2. Finite templates of nested vertex prefixes

Because the only eigenvalues of B are zero and one, there is a fixed integer n0 such that, for all integers t≥n0, the endpoint displacement B^t V is exactly a matrix polynomial in t with rational coefficients. This follows by separating the nilpotent generalized zero space (which dies by n0≤matrix size) and the unipotent generalized one space, where each matrix-power entry is a finite polynomial in t via binomial expansion. The separation can alternatively be computed by rational linear algebra on kernels of B^n0 and (B−I)^n0.

Consider all vertices of the level-m boundary with m≥n0, starting at zero. A vertex can be specified by a nested child occurrence path of length m−n0 from an initial letter occurrence of W_a, followed by the choice of a vertex in the fixed finite word T^n0(e) of the terminal letter e (endpoints included). At each nested step one gets the exact prefix displacement equal to the prefix-count row of that child occurrence times the displacement matrix at remaining depth, as in the companion §1. The final offset is one of the finitely many integer vertices of T^n0(e).

Such a nested path visits a sequence of states in which the strict moves between different states follow a DAG. It uses at most |E|−1 strict moves. Between strict moves it can stay in a single state only by its unique self-child occurrence, or not stay at all if there is no self child. Therefore there is a finite set of **templates** describing:
- which initial W_a letter occurrence;
- the strict-state path and exact chosen child occurrence for each strict move;
- the recurrent states visited, at which there are nonnegative integer dwell lengths ℓ_1,...,ℓ_s (number of consecutive self-child steps);
- the terminal vertex offset in T^n0(e).

The total number r of strict moves is fixed within the template; the admissibility condition for the dwell variables is exactly

    ℓ_1+...+ℓ_s = m−n0−r.

This imposes no hidden constraints: any such dwell choice specifies the same valid strict sequence, since self-child transitions do not change the state or available further child occurrences. Templates without a recurrent state have fixed length, and may be discarded for all sufficiently large m. There is at least one recurrent-state template for arbitrarily large m because T is nonerasing.

For any fixed template each vertex position is exactly a rational polynomial vector in m and the dwell lengths, for integers m≥n0+r. To prove this, expand the initial prefix and strict-move prefix parts using the polynomial matrix B^t V (with t≥n0 throughout). The remaining-depth t at any strict move is m minus a partial sum of dwell lengths and a fixed number of preceding strict moves, hence affine in these variables. In a dwell of length ℓ, the unique self-child prefix row is constant at each step. Its accumulated displacement is a sum of a fixed polynomial in t over a consecutive interval of remaining-depth integers, with endpoints affine in m and ℓ_i. Faulhaber's power-sum formula (or discrete antiderivatives in the binomial basis) makes that sum exactly polynomial in these endpoints, also valid for the empty interval ℓ=0. Add the fixed terminal vertex offset. This proves polynomiality without any approximation or spectral cancellation assumption.

## 3. Exact semialgebraic boundary limit

For a given template with s≥1 substitute M=m−n0−r and eliminate ℓ_s=M−Σ_{i<s}ℓ_i. Its polynomial vector becomes P_template(M,ℓ_1,...,ℓ_(s−1)) with nonnegative integer variables satisfying Σ_{i<s}ℓ_i≤M. Compute its actual total degree after cancellation; set d to the maximum of these degrees over all long-length templates (take d=0 if all polynomials constant or zero). All coefficients and degrees are effective rational data from §2.

If d=0, all vertices are uniformly bounded. Since they are integers and each boundary is simple, only finitely many unit-grid polygons can ever occur, so only finitely many similarity classes occur.

If d≥1, let H_template be the homogeneous degree-d part of P_template (zero when its degree is less than d). For M→∞, uniformly over the allowed dwell lengths,

    P_template(M,ℓ)/(m^d)
      − H_template(1,ℓ_1/M,...,ℓ_(s−1)/M) → 0,

since M/m→1 and the remaining lower-degree terms are O(1/m) on the scaled simplex. The allowed integer dwell grids divided by M fill the simplex

    Δ_(s−1) = {u_i≥0, Σ u_i≤1}

densely with uniform mesh O(1/M). For s=1 simply use a singleton zero-dimensional simplex. By uniform continuity of H on that simplex, the normalized vertex sets therefore converge in Hausdorff distance to

    Γ = ∪_{templates} H_template(1, Δ_(s−1)).

This is compact and semialgebraic, being a finite union of polynomial images of compact semialgebraic simplices; effective formula and cell decomposition follow from real quantifier elimination (only this effective finite-list step uses general semialgebraic machinery). At least one H_template is a nonzero homogeneous vector polynomial. Substituting first coordinate 1 leaves a nonzero polynomial (different monomials of fixed total degree correspond to distinct remaining monomials). It does not vanish on the full-dimensional simplex interior, or on the singleton for s=1. Hence Γ contains a nonzero point. Every normalized boundary contains its start at zero, so 0∈Γ and the diameter is positive.

As each unit edge becomes a segment of length m^(-d), its points lie within m^(-d) of its endpoint set. Thus the scaled closed boundary polylines themselves converge in Hausdorff metric to Γ, not just their vertices. Γ is connected, as Hausdorff limit of connected compact curves. We do not assert that Γ is a Jordan curve or has area zero: comb-type constructions may have boundary limit with positive area.

## 4. Finite filling choices

The filled polygons P_m have bounded diameter after this translation/scaling since every point lies in the convex hull of its boundary. Their boundaries converge to Γ of positive diameter, so their diameters are also uniformly bounded below for all sufficiently large m. Compactness of bounded closed subsets in Hausdorff topology gives cluster limits. Every such limit K contains Γ and has boundary ∂K⊆Γ.

For the latter inclusion, fix any Hausdorff-convergent subsequence of the compact filled polygons. At a point x∈∂K, points outside K can be chosen arbitrarily close to x, each at positive distance from K. There are also approximating points of the filled polygons tending to x. For sufficiently large indices a segment joining such an approximating point to a chosen outside point crosses that polygon's boundary in an arbitrarily small neighborhood of x. The boundary Hausdorff limit Γ contains x. Conversely Γ⊂K follows immediately because each boundary belongs to its filled polygon.

Since ∂K⊂Γ and Γ⊂K, membership in K is constant on every connected component of R²\Γ (both relatively open and relatively closed there). The unbounded component is excluded because K is compact. A compact semialgebraic subset of the plane has only finitely many complementary connected components, all semialgebraic and effectively decomposable. Hence there are only finitely many possibilities:

    K = Γ ∪ ⋃_{selected bounded complementary components U} U.

Each such candidate is compact because the finite union adds components whose boundaries are in Γ. Some candidates may not be actual limits; we assert only the finite upper list, not that every selection occurs. Because diameters do not vanish and all candidates lie in fixed compact bounds, normalization by diameter and centering is continuous. Their similarity classes form a finite list containing the full cluster set for the residue.

## 5. Combined consequence

Apply the above to each polynomial-displacement residue of the general finite-state flat-grid substitution theorem, and its exact spectral-phase cluster classification to each exponential-displacement residue. Only finitely many residues occur, including the extra blocking used here. Every polynomial residue has finitely many candidate shapes, and each exponential residue has either finite or continuum-many shapes. Thus the whole cluster set is either finite or of continuum cardinality for every finite-state flat square-grid boundary substitution satisfying the stated simple positive aggregate hypothesis, with no exponential-tile-count assumption left over. The next section will classify the realized subset of the effective polynomial candidate list. No guarantee of Jordan compact limits, nor resolution for arbitrary conformal (nonflat) subdivisions, is claimed. The source is Kenyon–Stephenson arXiv:1703.04371v1 §7 Q3. Standard matrix, Faulhaber, semialgebraic topology and Hausdorff compactness facts are used; novelty of the synthesis not asserted globally. No new Lean formalization is provided.

## 6. Exact filled limit in each polynomial residue (strengthening §§3–5)

In fact the filled-polygons cluster limit in each of these blocked polynomial residues is unique, and can be determined effectively. This resolves the previous ambiguity as to which complementary components are filled.

If d=0, replace the choice of a terminal vertex in §2 by a terminal directed unit edge of T^n0(e). Its two endpoint positions are given by the same polynomial template plus fixed terminal endpoint offsets. All such coordinate polynomials are constant after the dwell-variable elimination, by d=0; they produce a fixed finite directed edge list. Every long-length template is feasible for every sufficiently large m, because it has at least one self-dwell variable free to absorb the length. Thus the directed boundary edge sets themselves are eventually constant, notwithstanding different counts of duplicate template instances. The boundaries, which by hypothesis are simple, and their closed filled polygons are then eventually identical. This gives an effective exact finite-grid limit in each blocked residue when d=0.

Now let d≥1. We first establish degree bounds for the individual prefix contributions that are sharper than using the largest endpoint displacement degree alone.

* For every reachable state e, the endpoint displacement row D_e(t)=(B^t V)_e is a vector polynomial in t for t≥n0. Some fixed occurrence of e is reachable from the initial word at depth k0. The endpoints of its level-n descendant path differ by D_e(n), and belong to the boundary at level n+k0. The whole level-m boundary has diameter O(m^d) from the uniform template bound in §3. Therefore each D_e polynomial has degree at most d.
* For a recurrent state e let c_e be the prefix-count row preceding its unique self-child occurrence in T(e). In the descendant path from a fixed occurrence of e at depth k0, compare its starting vertex with the vertex reached by repeatedly selecting that unique self child n−n0 times and then the initial vertex of the terminal depth-n0 word. Their displacement is exactly Σ_{t=n0}^{n−1} c_e B^t V. This is again bounded by O((n+k0)^d). If the polynomial c_e B^t V were nonzero of degree j≥d, its discrete antiderivative would have nonzero leading coefficient in degree j+1 (componentwise Faulhaber), contradicting the diameter bound. Hence recurrent self-prefix displacements have degree at most d−1.

Use the fixed nested equal-child-subinterval boundary parameterization from the exponential-phase companion, with a consistent choice of child address at interval endpoints. Write P_m(t) for the translated unscaled path at parameter t, not the filled polygon. In its exact prefix expression

    P_m(t)= b_0(t)B^mV + Σ_{k=1}^m b_k(t) B^(m−k)V + α_m(t) v_(e_m(t)),

the same b_k(t) for k≤m appear in the level-(m+1) expansion. The new final prefix and terminal unit segments contribute only bounded differences. Along any address, at most |E|−1 steps are strict-state changes, the other steps all being self-child occurrences with prefix rows c_e. The first differences at remaining depth t'≥n0 satisfy:
- for a strict-change row, or initial prefix row, the displacement polynomials have degree at most d, so their differences are O((t'+1)^(d−1));
- for a self-prefix row, degree is at most d−1. If d≥2 the difference is O((t'+1)^(d−2)); if d=1 the difference vanishes for t'≥n0.

The finitely many remaining-depth terms t'<n0 have uniformly bounded size. Summing over at most |E|−1 strict changes and over the m possible self changes yields

    sup_parameter |P_(m+1)−P_m| = O(m^(d−1)).

This estimate remains valid for endpoint addresses, because either consistent finite prefix expansion gives the same path point. Combining it with the uniform O(m^d) position bound gives

    sup_parameter |P_(m+1)/(m+1)^d−P_m/m^d| = O(1/m).

Unlike in the exponential case this need not imply uniform convergence of the paths; indeed the boundary limit may have positive area. Consecutive sup distance tending to zero suffices for the filling.

By the polynomial template proof, the Hausdorff convergence of normalized boundary sets to Γ in §3 is in fact O(1/m). To obtain effective constants, bound the lower-degree polynomial terms by their rational coefficient 1-norm over the scaled simplex, the ratio M/m by 1−(n0+r)/m, and the simplex-mesh error by an explicit derivative bound for H times O(1/M). All constants in the preceding consecutive path-difference bound can likewise be computed rationally from finitely many displacement-polynomial coefficients, their first differences, and the finite list of exceptional t'<n0 and prefix rows.

Fix x outside Γ, so δ=dist(x,Γ)>0. For all sufficiently large m each normalized boundary stays distance at least 3δ/4 from x, and the sup distance of consecutive normalized paths is less than δ/4. The straight-line homotopy between these two continuous circle maps therefore avoids x. Their winding indices about x are equal, and as positively oriented simple polygon boundaries the indices are either 0 or 1. This proves eventual stabilization of the index at every x outside Γ. Consequently all possible filled cluster limits in §4 contain exactly the same complementary components: on any fixed component a sample point's eventually constant index decides membership. Hence the entire sequence of normalized closed filled polygons in the blocked residue converges to a single K, by Hausdorff precompactness and uniqueness of all cluster limits. Moreover the convergence has effective Hausdorff error O(1/m): for every point x with dist(x,Γ)>C/m for a sufficiently large common constant C, the same consecutive-homotopy argument is valid at all levels n≥m, so its membership agrees between the m-th filled polygon and the limit. A point in their symmetric difference is therefore within C/m of Γ; Γ belongs to K and is within O(1/m) of the m-th boundary, giving the two directed Hausdorff bounds.

The selection is effective. Compute a semialgebraic decomposition of Γ and its complement; choose a rational point in each bounded connected component (each is open, and the decomposition may be used to enumerate a rational point belonging to the component). Compute a positive rational lower bound for its distance δ from Γ, by searching decreasing positive dyadic radii and testing intersection with Γ using real quantifier elimination. The explicit O(1/m) estimates for both boundary Hausdorff error and consecutive-path sup error give a finite threshold after which the winding index at that point cannot change. Compute the winding index of the actual finite positively oriented polygon at or beyond that threshold, using exact rational ray crossing or any exact polygon membership test (the point is away from its boundary). Its normalized vertex coordinates are rational since m^d is integer. The region K is then exactly Γ together with those bounded complementary components for which this index is 1. This is an effective semialgebraic description of the unique limit, without a polynomial-time claim for the decomposition, threshold, or word construction.

**Final combined statement.** Every finite-state flat-grid simple-boundary substitution in the stated model has a complete compact-shape cluster classification: after finite spectral blocking, polynomial-displacement residues converge to explicitly determinable compact semialgebraic filled shapes (including eventual finite-grid polygons when d=0); exponential residues have the exact continuous phase family of the companion. The total cluster set is therefore the union of finitely many effectively specified polynomial limits and finitely many exact phase images, and is finite or continuum. This still concerns Hausdorff compact shapes, which may be non-Jordan; it does not cover arbitrary nonflat conformal subdivisions.
