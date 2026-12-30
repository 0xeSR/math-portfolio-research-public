# Golden lower bound for arbitrary fixed-corner rectangular macro algorithms (K023)

**Exact primary source:** Richard Kenyon, *Tiling a rectangle with the fewest squares*, arXiv:math/9411215v1, §4, p. 6 of PDF. He asks optimization of algorithms like his nested-corner construction and conjectures golden decay factor (3−√5)/2 as lower bound. The previous manuscript proves this lower bound for transverse strip algorithms (with a strict uniform gap in that narrower class). We now prove it for arbitrary finite square layouts between rectangular residuals touching the same fixed corner, even if intermediate untiled sets are not rectangular. This proves the stated lower-bound conjecture for that natural generalized rectangular-endpoint class, **not** the optimal uniform rate, and not all algorithms with nonrectangular residual at every positive stage.

## Theorem

Let x,y>0 with x/y irrational. Tile the x×y rectangle successively with disjoint squares; suppose there is a sequence of unbounded square counts n at which the untiled portion is a single positive rectangle w_n×v_n at the fixed upper-right corner. Arbitrary finite layouts are allowed between those times. If remaining area A_j ≤ C λ^j for every individual square j (fixed C>0, 0<λ<1), then λ≥φ^−2, where φ=(1+√5)/2. No bounded-aspect hypothesis is needed. More precisely, at every rectangular macro endpoint, the maximum of w_n,v_n is at least max(x,y)/[C_0(n+1)^2 φ^n] for an absolute constant C_0. If residual aspect is bounded, the area consequently has the lower bound up to a polynomial factor at the endpoints. This includes the macro improvements developed in K023_CORNER_MACRO.md.

## Finite rectangle with one missing corner: electrical response

Add the untiled rectangle as a distinguished tile; the finite tiling by n squares and one rectangle is axis-parallel. To justify alignment if not assumed, every tile has a positive-side adjacency chain to the outer boundary (choose generic segments between interior points avoiding the finite vertex set); squares and rectangle meeting along a positive edge share orientation axes. The outer rectangle has fixed axes.

Construct the usual horizontal-segment graph: nodes are maximal connected horizontal segments of tile boundaries (at the same height); a square gives a unit conductance edge between its bottom and top segments. A node's upward/downward widths balance by equality of interval lengths on each side, except at the outer top and bottom. The voltage at each node is its height; current through a square is its side length. The distinguished rectangle would give an edge of conductance w/v between outer-top node A and its bottom node C. Outer-bottom node B has voltage zero; top A has voltage y; C has voltage y−v. Remove the distinguished edge, whose current would be w. Ignore components disjoint from A,B,C, which have no effect on effective response. The only sources in the remaining network are outer top current x−w, hole-bottom current w, and outer bottom −x. A and C are distinct since v>0. If C=B, the hole spans full height; its inverse update is x=w+a v, y=v, with a the effective conductance of the remaining two-terminal network. Here a≤n and the inverse shear estimate is immediate (including no path, a=0).

Otherwise eliminate interior vertices by the Dirichlet form. The reduced network on distinct A,B,C is an effective triangle with nonnegative conductances a=AB, b=AC, c=BC: the harmonic voltage of a boundary basis vector is nonnegative and at most one, so off-diagonal entries of the response are nonpositive. This is a rational network because the original conductances are 1 and the Dirichlet system has rational entries and invertible component-wise matrices. Its diagonal response at A is a+b≤deg(A)≤n: the minimizing energy of the voltage A=1,B=C=0 is at most the trial voltage one at A and zero at all other nodes. Thus a,b≤n.

Kirchhoff at A and C gives, with all current signs outward,
    x−w = a y + b v,
    w = c(y−v) − b v.
Consequently x=(a+c)y−cv. If c=0 this forces rational x/y=a, contradictory to our input. So c>0. Solve for x,y in terms of w,v:
    (x,y)^T = M (w,v)^T,
    M = [[1+a/c, a+b+ab/c],
         [1/c,   1+b/c]].
Indeed y=(w+(b+c)v)/c, x=(a+c)y−cv. The determinant is exactly 1, but we need only an upper bound on its norm. All entries nonnegative. With a,b≤n, c>0, the entry sum is ≤2+2n+(n+1)^2/c.

## Off-diagonal conductance lower bound: the new ingredient

For any network of n unit-resistance edges (parallel edges allowed) with three grounded boundary labels as above and c>0, show c≥φ^−n. There is a B-to-C path avoiding A, since c is the inward current at B with C voltage one and A,B zero; a positive contribution must come from a connected path of positive-voltage vertices to C. Choose a shortest such path B=p_0,p_1,...,p_k=C. It has no nonconsecutive edges between its vertices (such an edge shortens the path while avoiding A). Denote by m_i≥1 the parallel multiplicity of the ith edge, and by s_i the number of edges incident to internal vertex p_i that go off the path, including edges to A. Loops do not affect energies and can be ignored. Off-path incidences counted here are distinct edges (each has only one path endpoint). Thus k+sum_{i=1}^{k−1}s_i≤n.

Ground every vertex off the path and keep all parallel path edges, all internal-vertex shunts, and the boundary values B=0,C=1. On the path the true harmonic potential is at least the comparison potential by the maximum principle: all discarded off-path neighbors have nonnegative potential. The current entering B from the true network is therefore at least the current I_0 along the first path edge in this grounded chain. This statement includes possible other B neighbors, all nonnegative. For k=1 it is direct.

In this chain, let u_i be the potential and I_i be the current oriented from p_{i+1} to p_i. Starting with (u_0,I_0)=(0,I_0), the ith edge and ith internal shunt update are
    u_i=u_{i−1}+I_{i−1}/m_i,
    I_i=I_{i−1}+s_i u_i.
The shunt update stops before p_k=C; u_k=1. These are the nonnegative shear matrices H(r)=[[1,r],[0,1]] and V(s)=[[1,0],[s,1]], with r_i=1/m_i≤1 and nonnegative integer s_i. The Euclidean operator norm of H(1) or V(1) is φ (eigenvalues of H(1)^T H(1) are (3±√5)/2). H(r) for r∈[0,1] has norm≤φ by entrywise dominance of its action on absolute vectors. V(s)=V(1)^s. Multiplying norms therefore gives
    1=u_k≤||(u_k,I_{k−1})||≤φ^(k+Σs_i) I_0 ≤ φ^n I_0.
Hence I_0≥φ^−n and c≥I_0. This proof does not use a spanning-tree-count estimate, and permits arbitrary topology of the off-path ground network.

Combining bounds gives ||M||_∞≤2+2n+(n+1)^2 φ^n≤3(n+1)^2φ^n. The full-height case also satisfies this bound. Therefore max(w,v)≥max(x,y)/[3(n+1)^2φ^n]. For balanced aspect, wv≥max(w,v)^2/R where R bounds aspect.

## Exponential decay without bounded aspect

If every prefix has A_j≤C λ^j, the side of the next square is ≤sqrt(A_j). Starting at a rectangular endpoint n, all later squares lie in the residual rectangle. Their total side lengths are at most sqrt(C)λ^(n/2)/(1−sqrt(λ)). Since untiled area tends to zero, projections of the later squares cover the residual's horizontal and vertical intervals up to null sets (Fubini: a positive-length missing projection would leave positive area). Thus max(w,v) ≤ sqrt(C)λ^(n/2)/(1−sqrt(λ)). With the finite bound for arbitrary endpoint n→∞ we obtain (φ sqrt(λ))^n≥constant/(n+1)^2, forcing φ sqrt(λ)≥1. The golden rectangle attaining φ^−2 by repeated full-side cuts shows the individual lower bound is sharp, although the uniform optimum over *all* inputs still may be strictly larger.

## Scope and verification

The response argument and path domination are written proofs. The lower bound works for all arbitrary square placements between any unbounded sequence of axis-parallel fixed-corner rectangular endpoints. No condition that the endpoint macro step itself is a transverse strip is used. It does not cover general algorithms lacking those endpoints, nor identify the exact optimal uniform rate. The previous strict uniform gap for strips does not follow for this broader class. The source does not mathematically define the admissible class of "similar algorithms"; this proves its explicit golden bound in a broad natural model while leaving general optimization open.
