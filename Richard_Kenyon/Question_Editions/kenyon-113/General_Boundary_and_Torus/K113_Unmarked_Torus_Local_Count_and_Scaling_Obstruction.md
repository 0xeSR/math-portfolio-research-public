# K113: unmarked toroidal lift-acyclic orientations, exact local counting, and a global scaling obstruction

## Source and scope

Kenyon–Miller–Sheffield–Wilson, *Bipolar orientations on planar maps and SLE12*, arXiv:1511.04068v2, §6 p.29, propose extending bipolar-map theory to the torus and a disk with four alternating boundary poles. On a finite closed surface there cannot be a globally acyclic orientation with no poles, so the natural torus substitute used in the existing K113 work is that every vertex has both directions and the lift to the universal cover is acyclic. The following completely characterizes that unmarked torus class by local conditions and provides an exact counting model on each fixed embedded graph, with no seam choice. It also proves that even the same limiting flat modulus and microscopic oriented graph law do not determine the scaling of extremal successor cycles. A scaling limit for the *uniform random torus-map ensemble* is not established or refuted.

## 1. Disk index formula for arbitrary face degrees

Let a finite map be cellularly embedded in a disk with simple boundary (parallel-edge digons allowed). Assume every interior vertex has both signs, and no interior facial walk is a directed closed walk (in either orientation around that face). For interior vertex v let k_v≥1 count incoming blocks, also equal to outgoing blocks in circular order. For an interior face f with degree d_f, let s_f≥1 count source corners on its facial walk, equal to the number of sink corners. Then there are exactly d_f−2s_f mixed corners (one incoming, one outgoing dart). Boundary vertex v has c_v direction changes between the two ends of its angular list; let δ_v equal one if the two boundary darts have opposite signs, zero otherwise. Thus c_v≥δ_v. Let p count the boundary extrema (vertices with same-sign boundary darts), so ∑δ_v=B−p.

Count mixed corners by vertices and faces, keeping repeated facial corners as separate occurrences:
    2∑_{v interior} k_v + ∑_{v boundary} c_v
       = ∑_f(d_f−2s_f)
       = 2E−B−2F−2∑_f(s_f−1).
Euler's identity E=V_int+B+F−1 rearranges this to
    2∑_{int}(k_v−1) + ∑_{bd}(c_v−δ_v) + 2∑_f(s_f−1)=p−2.       (1)

No global acyclicity assumption was used. For a directed boundary circuit p=0, hence (1) is impossible under the local hypotheses.

## 2. Unmarked local recognition on closed surfaces

Let G be a finite cellular graph on a closed orientable surface Σ of genus g≥1. Assume every vertex has at least one incoming and one outgoing dart. Then the following conditions are equivalent:
1. The lift of the orientation to the universal cover is acyclic.
2. No facial boundary walk is directed cyclically.

The implication 1→2 is immediate: a facial walk is contractible on Σ and would lift to a directed closed walk, from which a directed cycle can be extracted. For 2→1, the universal cover is a plane (Euclidean or hyperbolic topologically); the lifted embedding is locally finite and cellular. If it contains a directed closed walk, choose a simple directed cycle inside it. Such a cycle is an embedded Jordan curve, with distinct vertices except its endpoints (including the possible parallel-edge digon). It encloses a compact topological disk comprising finitely many lifted cells. Lifted faces are locally finite and no face can straddle the cycle. All disk-interior vertices retain both signs and all its interior faces retain the no-directed-face condition. But its boundary has p=0, contradicting (1). Thus there is no directed cycle upstairs.

This completely removes the global contractibility test in the intended no-pole surface model; it is much simpler than the earlier rational homology-circulation test on the torus and works in every positive genus. It does not apply to arbitrary directed graphs on a surface with interior global sources/sinks, where the disk inequality may fail.

On a closed surface, count mixed corners without a boundary:
    2∑_v k_v=2E−2∑_f s_f.
Using V−E+F=2−2g gives the index identity
    ∑_v(k_v−1)+∑_f(s_f−1)=2g−2.                            (2)
For the torus g=1 every term is nonnegative, so each vertex has exactly one contiguous incoming and one contiguous outgoing block (k_v=1); each face has exactly one source corner and one sink corner (s_f=1). Thus every unmarked lifted-acyclic no-pole torus orientation is locally bipolar at every vertex and face. Conversely these local conditions imply lift acyclicity by the theorem above. For torus triangulations each face has exactly one mixed corner and each vertex exactly two.

For every higher genus only a bounded total excess 2g−2 is permitted, independent of graph size. Thus local saddle defects are topologically controlled.

## 3. Exact torus cardinality via corner b-matchings and two parity tests

Fix an unmarked torus triangulation G (loops/parallel edges allowed as embedded darts). Construct its corner incidence graph between primal vertices v and triangular faces f, with one incidence edge for each separate corner. Select a subset of corners such that:
* each face has exactly one selected corner;
* each primal vertex has exactly two selected corners.

These are bipartite b-matchings with capacities 1 and 2. They are precisely the candidates for the mixed-corner patterns of locally bipolar orientations. A necessary and sufficient additional condition is two Z/2 periods vanish.

To prove this, truncate each primal vertex into a small circle with one vertex for every incident dart, and edges joining consecutive darts along the circle. Retain an original connection edge for each original undirected edge joining its two darts. The truncated graph is cellular on the torus; its faces are small primal-vertex polygons and expanded original triangular faces. This graph with its corner edges separates all darts even for loops and parallel original edges.

Work over F₂. Assign the 1-cochain ω on the truncated graph with value one on original connection edges, and value one on a corner edge iff that corner is selected. A dart potential t(d)∈F₂ encodes outgoing/incoming sign. The equation dt=ω says exactly that the two darts of every original edge have opposite signs, and consecutive darts at a primal vertex differ iff their corner is selected.

The cochain is closed: around a small vertex face its sum is two selected corners, zero modulo two; around an expanded triangular face it is three connection edges plus one selected corner, four modulo two. Therefore ω defines a cohomology class in H¹(torus;F₂)≅F₂². A dart potential exists iff that class vanishes, equivalently iff its periods on any two homology-basis cycles vanish. If so, the truncated graph is connected and all solutions differ by a constant in F₂; hence exactly two original orientations, global reversals. Both satisfy the required local bipolarity and thus lift acyclicity. Conversely every lifted-acyclic no-pole orientation gives such a mixed-corner choice with exact cochain. This is an exact two-to-one correspondence, with no orientation choice omitted.

An explicit finite coefficient formula follows. Fix two cycles γ₁,γ₂ in the truncated graph forming a mod-two homology basis. Let a_i be the mod-two number of original connection edges used by γ_i (count multiplicities), and h_i(c) the mod-two incidence of the corner edge c with γ_i. For ε∈F₂² define
    Z_ε = [∏_v x_v²] ∏_{f} (∑_{corners c of f} (−1)^{ε₁ h₁(c)+ε₂ h₂(c)} x_{v(c)}).
This polynomial coefficient enumerates capacity-valid corner selections weighted by the corresponding twist signs, including repeated corners as separate summands. Fourier orthogonality on F₂² selects zero cohomology periods, giving the exact count of unmarked lifted-acyclic no-pole orientations of G:
    N(G) = (1/2)∑_{ε∈F₂²} (−1)^{ε₁a₁+ε₂a₂} Z_ε.         (3)

Here G is a fixed embedded map with distinguishable darts; automorphism quotient or a rooted-map convention can be imposed separately. A rooted embedded graph has no nontrivial dart-fixing automorphism in the usual combinatorial map representation, so (3) counts its orientations without additional symmetry factors. Reversal is a different orientation unless orientations themselves are deliberately quotiented by reversal. Formula (3) makes the unmarked torus model explicit as a local capacity-constrained corner model with two topological parity restrictions; no seam decomposition appears. Summing (3) over rooted triangulations gives an exact finite count specification for the natural uniform rooted torus orientation ensemble, but no closed asymptotic of that sum is claimed.

The same construction generalizes to positive genus and general face degrees: require an even positive number 2k_v of selected corners at each vertex and d_f−2s_f at each face, s_f≥1. Face parity makes the 1-cochain closed, there are 2g parity periods, and a compatible selection again gives exactly two orientations. Equation (2) restricts their total deviations from the torus counts.

## 4. Counterexample to local-data/modulus determination of extremal-cycle scaling

On the infinite square lattice with diagonals from (i,j) to (i+1,j+1), orient every edge in the directions E=(1,0), N=(0,1), NE=(1,1). The universal height x+y strictly increases along every directed edge, so the lift is acyclic; each vertex has a single contiguous incoming and a single outgoing block. Its leftmost outgoing successor is the north edge (in the ordinary plane embedding with y vertical, the counterclockwise extreme of the outgoing block). The reversed convention selects the east edge instead; exchange x and y in the following construction if needed.

For N≥3 and integer shear s let the torus quotient lattice be
    Λ_{N,s}=span_Z{ (N,0),(s,N) }.
The directed triangulation is well-defined on the quotient because all edges and their orientations are translation-invariant. It has exactly N² vertices, 3N² edges and 2N² triangles. All these finite torus maps are unmarked examples of the preceding model. They have the same asymptotic rooted local graph law for any s in [0,N−1] as N→∞: every nonzero period vector has Euclidean norm at least N, so any fixed-radius neighborhood eventually embeds injectively in the same infinite oriented triangulated lattice. In particular choose s=0 and s=1. After scaling positions by 1/N, their flat torus periods are (1,0),(0,1) and (1,0),(1/N,1); both converge to the square modulus. Their maximal edge lengths tend to zero, their vertex counts and normalized spatial area measures agree in the limit. Identifying fundamental coordinate cell representatives, only O(N) wrapping edges differ in the two combinatorial data.

However their north-successor permutations have markedly different global cycle structures. A north path repeats its initial vertex after the least positive k for which (0,k)∈Λ_{N,s}. Writing (0,k)=a(N,0)+b(s,N) gives k=bN and N a+s b=0, so b must be a positive multiple of N/gcd(N,s). Conversely this choice works. Thus every north-successor cycle has the exact length
    L(N,s)=N²/gcd(N,s),
and there are exactly gcd(N,s) such disjoint cycles. It follows:
* s=0: N cycles, each length N;
* s=1: one Hamiltonian cycle of length N².

For uniform rooting, the extremal-successor cycle containing the root therefore has length/√|V|=1 in the first family and N in the second; its length/|V| tends to zero and one respectively. The number of cycles also differs macroscopically. In fact on the near-square subsequence with any s dividing N, formula L=N²/s realizes many distinct length scales.

This is a rigorous counterexample to any proposed unique global extremal-tree/forest scaling law based solely on microscopic orientation law, short edges, area, and limiting conformal modulus of the torus. It is not a counterexample to a specific uniform random-map ensemble theorem: those random weights might suppress one or both deterministic families. It identifies a concrete winding-data obstruction which must be controlled statistically, rather than merely saying the source was underspecified.

## 5. Reproducible checks and status

The accompanying exact integer script k113_torus_local_check.py enumerates all orientation sign choices and all eligible corner assignments independently on the 1×1 and 2×2 toroidal triangulations (retaining distinct darts). It checks exact agreement and two-to-one reversal multiplicity:
* N=1: 6 orientations, 9 capacity-valid assignments, 3 parity-compatible assignments;
* N=2: 210 orientations, 297 capacity-valid assignments, 105 parity-compatible assignments.
It also checks all shears 0≤s<N for N=3,…,40 against the exact permutation cycle formula.

The local characterization and counting formula close the finite no-pole lifted-acyclic unmarked torus model mathematically. Uniform random-map counting asymptotics and torus SLE/LQG scaling remain open. The global obstruction above is an exact counterexample to a local-data-determination formulation, not to the unqualified original request for an extension of the theory. No novelty priority or full Lean verification is claimed.
