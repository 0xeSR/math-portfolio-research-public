# No fixed-graph local skein elimination of a directional multiweb on the square torus: all ranks n≥4, patches of arbitrary size

## Exact result

Let G be the square torus graph on (Z/(2m)Z)^2, m≥3, bipartition by coordinate-sum parity. Fix n≥4 and partition the n colors into four nonempty sets C_E,C_W,C_N,C_S. For color c in C_d, use the perfect matching joining every black vertex to its neighbor in cardinal direction d. Superpose all n matchings to produce an n-multiweb M: the multiplicity on an edge with black-to-white direction d is |C_d|. In particular, all edges have positive multiplicity.

**Theorem.** For every contractible disk patch of this embedded graph, the open tensor of the restricted M is not in the linear span of the open tensors of ANY OTHER multiplicity fillings on that same graph, with its exterior edges and multiplicities fixed. This holds for patches containing arbitrary numbers of vertices, cycles, or faces, not just a single cycle. The connection is locally trivial on the patch. Consequently no valid disk-local fixed-graph skein identity preserving arbitrary exterior tensor data can eliminate M, even allowing signed coefficients, unrestricted patch size, and any number of alternative fillings.

Here a disk patch is any collection of vertices and internal edges lying in an embedded closed disk, with cut edge ends treated as exterior slots. Internal candidate edges must lie in the disk. An exterior edge can be cut without placing its other endpoint in the disk; all its open slots are retained. The result applies in particular to all disk-supported multiweb skein identities in the fixed-graph sense of Douglas–Kenyon–Shi, arXiv:2205.05139, §5.1.1. The whole torus graph is not such a disk patch.

## Proof

Choose one lift of the disk to the universal covering plane of the square torus. All its vertices have consistent integer coordinates there, and all its internal edges are lifted nearest-neighbor square-grid edges. Boundary cuts retain the external multiplicity at each cut edge.

Evaluate the open tensor on one specific exterior basis assignment: use the actual set of exterior colors supplied by the directional matching decomposition of M, in any fixed slot ordering compatible with the alternating conventions. Every nonzero term in the standard epsilon tensor contraction must use each of the n colors exactly once at each internal vertex. On every locally identity edge, the colors at its endpoints agree. Thus for each color c, its internal edges form a perfect matching of exactly those internal vertices not already occupied by exterior c-slots. This vertex set is fixed by the chosen external assignment, independently of the candidate interior multiplicities.

Let B_c and W_c be the resulting black and white available vertices for c. Their sizes are equal, say k_c, since the original coloring gives a matching. For c∈C_d let v_d be the corresponding unit coordinate vector (E=(1,0), W=(-1,0), N=(0,1), S=(0,-1)). For every bijective matching P of B_c into W_c using internal grid edges,

    sum_{(b,w)∈P} <v_d, w−b>
       = sum_{w∈W_c} <v_d,w> − sum_{b∈B_c} <v_d,b>.

The right side depends only on the fixed vertex sets. For the original directional color matching each summand on the left is 1, so the right side equals k_c. Every nearest-neighbor edge of the square grid satisfies <v_d,w−b>≤1, with equality only when w=b+v_d. Since any matching has exactly k_c edges, equality of the sum to k_c forces equality for each edge separately. For each b there is at most one neighbor b+v_d. This forces the entire color matching to be the original directional matching.

Apply this independently to all n colors. Every nonzero contraction at the chosen boundary assignment must have precisely the original color set on each internal edge, and therefore precisely the original multiplicity vector M on the patch. No other candidate filling contributes a nonzero value at this assignment.

For M itself the original coloring supplies a nonzero term. In the normalized exterior-power convention its unique internal edge-color set assignment yields the product of nonzero alternating tensor entries and identity wedge transport entries, hence is nonzero. Alternatively expand parallel edge multiplicities into distinct copies: permuting the copies permutes the same color entries at BOTH endpoint tensors and therefore preserves their product sign, so all terms with that edge-color set contribute the same nonzero sign. The chosen exterior slot ordering remains fixed. In either convention the original open tensor evaluates nonzero.

A linear combination of other candidate tensors evaluates to zero on the same exterior assignment. Hence no such combination equals M's tensor. This proves the assertion, including arbitrary patch size and signed coefficients. Outside contraction cannot salvage a universal local identity because it must hold for arbitrary exterior data.

## General mechanism

This is a frozen-dimer certificate using a supporting linear functional. More generally, take any bipartite embedded periodic graph with a disk lift to a vector-coordinate model, and a decomposition of a multiweb into n color matchings. If for each color c there is a linear functional ell_c such that every eligible internal black-to-white edge has ell_c(w−b)≤a_c, every edge of that color's chosen matching attains equality, and there is at most one maximizing eligible edge from each black vertex, then every disk-local filling has the same private-boundary-entry argument. The square torus supplies all four directional maximizers and therefore covers every edge positively in every rank n≥4. The functional can depend on c; the sums are fixed by the exposed boundary colors.

## Contrast with earlier obstruction and exact remaining scope

The earlier single-cycle obstruction ruled out local elimination by a single cycle of arbitrary length. The proof above removes the single-rim restriction entirely. It rules out all disk-shaped multicycle supports, all alternative multiplicity vectors, negative as well as positive coefficients, and all ranks n≥4. No analytic assumptions or finite search are used. It is an exact negative answer to the general fixed-graph disk-local reduction mechanism.

This is NOT a counterexample to the existence of general higher-rank geometric reduction on arbitrary surfaces. A geometric skein calculus can leave the original graph, introduce auxiliary edges, create new vertices, change the topology of the internal network, or declare this web reduced. The displayed functional bound depends on the eligible edges of the original embedding and does not rule out those operations. Indeed, for SL3, DKS distinguish reduced (irreducible) webs from reducible ones, so the mere existence of fixed-graph irreducibles cannot disprove the existence of a geometric basis. The annular signed polynomial basis is already known (Cremaschi–Douglas, arXiv:2407.04178); arbitrary-rank positive annular reduction remains tied to Stembridge's conjecture (Pylyavskyy, arXiv:2611.29860v2, Theorem 1.5). The original K283 is still partial.

Source pointers: DKS arXiv:2205.05139v1, §5 opening and §5.1.1, especially pp.19–22. No claim that the frozen-matching idea itself is novel; this precise no-go scope is a written result independently reviewed at its stated scope.

## Stronger global fixed-graph obstruction: separating flat connection

In fact M's trace is not in the constant-coefficient linear span of the traces of *all other n-multiwebs on the original square torus graph*, even with globally supported identities and no disk restriction. We prove this by choosing a specific one-parameter flat diagonal connection.

Let m_d=|C_d|≥1, let L be their least common multiple, and for c∈C_d put p_c=(L/m_d)v_d, an integer vector. Then

    Σ_c p_c = L(v_E+v_W+v_N+v_S)=0.

For a directed nearest-neighbor edge b→w with cardinal step s∈{E,W,N,S}, including edges across torus periods, define its transport to be the diagonal matrix with cth entry z^{<p_c,s>}, for z>0. Reverse edges have inverse matrices. All edge determinants equal 1 by Σ_c p_c=0. The connection is flat: any contractible loop lifts to a closed loop in the plane, so its summed coordinate step is zero and the product of its diagonal transports is identity. Noncontractible loops may have nontrivial monodromy.

On this connection every nonzero contraction term in a closed multiweb trace corresponds to an edge-coloring by n perfect matchings. If there are N black vertices, each color has exactly N edges, all black-to-white. The Laurent exponent of its corresponding monomial is

    E = Σ_c Σ_{(b,w) of color c} <p_c,s(b,w)> ≤ Σ_c N L/m_{d(c)} = 4NL.

Equality requires that EVERY edge of each color c has step v_{d(c)}, because each term is bounded above by L/m_{d(c)}, with equality exclusively in its designated direction. This forces the unique directional coloring decomposition described in the theorem. Its multiplicity assignment is exactly M. Thus only M has a Laurent monomial z^{4NL}. It occurs with nonzero coefficient: in normalized exterior-power notation there is only one color-set assignment achieving equality, contributing the product of nonzero alternating tensor entries; in an expanded parallel-copy convention any copy permutations preserve the product sign, as above. There can be no cancellation. Every other multiweb has all Laurent exponents strictly below 4NL (or its trace vanishes).

If a constant-coefficient signed identity expressed Tr(M) as any linear combination of traces of other multiwebs, evaluation at these flat connections would produce an identity of finite Laurent polynomials in z with contradictory coefficients at z^{4NL}. Therefore no such identity exists. Even allowing a finite collection of arbitrarily large noncontractible patches cannot yield an elimination of M using only alternative multiwebs on the same original graph, with genuine trace-preserving operations.

This supplies a family of globally exposed trace vectors: vary the four positive integers m_E,m_W,m_N,m_S with sum n. There are binom(n−1,3) distinct multiplicity vectors of this type, and each corresponding trace has a separating diagonal connection as above. In particular these traces are linearly independent, even modulo the span of all non-directional fixed-graph multiwebs. This last statement follows by applying to each candidate directional vector its own Laurent highest-coefficient functional, which annihilates every other multiweb trace.

The result does not rule out identities with coefficients depending on the connection (those would not be universal integer skein relations), nor identities with terms outside the original fixed graph. A reduced geometric basis may naturally include these exposed multiwebs. Hence this is a genuine unrestricted fixed-graph non-elimination theorem, not a proof that unrestricted geometric reduction itself is impossible.

## Global branching necessity beyond the original graph

The same example supplies an exact obstruction to *any loop-only crossingless geometric reduction on the torus*, even allowing arbitrary new embedded loops unrelated to G and signed coefficients. This is a distinct statement from fixed-graph non-elimination; it is not a counterexample to geometric reduction allowing branching reduced webs.

Use diagonal commuting holonomies X=diag(x_1,...,x_n), Y=diag(y_1,...,y_n) around the two torus generators, with product x_i=product y_i=1, placed on the corresponding seams. The directional joint coloring of M supplies a Laurent monomial whose x-exponent vector for each c is m,−m,0,0 on the color classes C_E,C_W,C_N,C_S respectively (the period is 2m, and there are m black vertices of the appropriate parity at a seam). Its y-exponents are 0,0,m,−m on those classes. Call these vectors a,b. The coefficient is nonzero, since evaluating at the separating flat connection above (equivalent by diagonal gauge to putting x_c=z^(2m p_c,x), y_c=z^(2m p_c,y) on seams) gives it the unique highest exponent 4NL. All other colorings of M lie at smaller exponent; in particular none can cancel this monomial.

Laurent monomials on the diagonal determinant-one torus are classified by each exponent vector modulo multiples of the all-ones vector. The pair [a],[b] is not proportional even over Q: subtract the entries of any east and west color to get differences (2m,0), and subtract any north and south color to get (0,2m). Therefore the classes span a two-dimensional subspace.

For any union of disjoint embedded simple closed curves on the two-torus, every noncontractible component has the same primitive homology slope (u,v) up to sign, since disjoint simple essential curves have zero algebraic intersection. A component labelled by any exterior representation in either orientation contributes its character at X^u Y^v or its inverse; contractible components contribute constants. Each character monomial has exponent vector pair (u d, v d) for some integral vector d (including determinant shifts), and multiplying components still gives a pair of proportional classes modulo the all-ones vector. The same argument holds for any finite-dimensional SL_n representation character, not just exterior powers. Consequently no such loop-only diagram contains the Laurent monomial ([a],[b]). Laurent monomials with different exponent classes are linearly independent on the diagonal determinant-one torus, so neither a signed nor a positive linear combination of these diagrams can have Tr(M) as its trace.

This proves that branching or crossing-type geometry is essential in any trace basis that contains loop-only diagrams on the torus for all ranks n≥4. This is consistent with the already-known existence of non-loop reduced webs for SL3. It rules out a natural global loop-linearization hope without imposing an original-graph or seam-width restriction, but leaves the full higher-rank branching-web geometric reduction question open.
