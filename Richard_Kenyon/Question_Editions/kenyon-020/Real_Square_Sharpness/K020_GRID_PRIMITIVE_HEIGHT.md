# K020: the square-lattice tree constant is attainable as an asymptotic primitive rectangle-height rate

## Statement

Let (H) be the supremum of ((log_2 q)/m) over real-square tiled primitive integral rectangles of longer reduced side (q) and (m) squares, equivalently the two-terminal plane unit networks in K020. Let (S) denote the supremal spanning-tree count per edge over connected planar multigraphs, from K021. Then

    2 Catalan/(pi log 2) <= H <= log_2 S.

Consequently the optimal coefficient (c_-=1/H) in Kenyon's logarithmic lower bound obeys

    1/log_2 S <= c_- <= pi log 2/(2 Catalan).

In particular the **square-lattice value for the upper bound on the optimal lower coefficient** is attained as an asymptotic height rate, even after dividing numerator and denominator by their entire common gcd. If Kenyon's planar spanning-tree extremal conjecture (S=exp(2 Catalan/pi)) holds, the two bounds match and give the exact sharp lower coefficient. This does not assume that conjecture, and does not prove it. The nontrivial new point is that square-lattice tree counts can be converted into primitive heights with sublinear overhead: merely knowing the tree-count asymptotic itself says nothing about the common gcd.

The finite exact statement is as follows. For the (n)-by-(n) square grid (G_n), (n≥2), there exists a connected planar unit-resistance multigraph with cofacial distinct terminals, at most (2n(n-1)+O(n\log n)) edges, and primitive two-terminal height at least

    τ(G_n) exp(-O(n log n)).

The constants are absolute; the argument gives explicit ones and a deterministic finite construction. The proof uses the already established K020 port-specialization and integer-square upper construction, but does not rely on the planar spanning-tree upper conjecture or a generic modular-rank supposition.

## 1. A primitive boundary determinant polynomial

Put (m=2n(n-1)). Fix the top-left corner (o) as ground. Let (A) be the reduced Laplacian of the grid after removing the row and column of (o); it is integral symmetric. Add (s=n-1) variable-conductance ports joining the ground to the other (n-1) vertices (v_1,\dots,v_s) of the top row. They are cofacial, and their arcs can be drawn as a fan on the outer face without crossing, including a parallel arc when an ordinary grid edge already connects the vertices. Let

    f(z_1,...,z_s)=det(A+Σ_j z_j E_{v_j v_j}).

By the matrix-tree theorem its coefficients are nonnegative integers, and the constant term is exactly τ(G_n). Its expansion in the diagonal variables is

    f(z)=Σ_{J⊆{1,...,s}} det A[V'\setminus v_J,V'\setminus v_J] · ∏_{j∈J} z_j,

where V' is the set of nonground vertices and v_J is the chosen subset of boundary vertices. Each coefficient also counts spanning trees containing exactly the specified proposed port edges, so every coefficient ≤2^m (only the ordinary-edge subset is still variable).

**Claim:** the gcd of all coefficients of (f) is one.

To prove it fix any prime p and work over F_p. Put (U=\ker A); extend vectors by setting their ground coordinate to zero. The map (U\to F_p^{s}) given by the top-row coordinates other than (o) is injective. Indeed, if all top-row coordinates vanish, the reduced Laplace equation at each nonground top-row vertex forces the vertex immediately below it to vanish (its sole neighbor in the next row has coefficient −1). The equation also holds at the omitted ground vertex: the full Laplacian has row sum zero, so all its nonground entries acting on the extended vector are zero, and its ground entry is zero by column-sum zero. Thus the top-left corner equation forces the remaining next-row vertex to vanish as well. Inductively, in any row that vanishes together with the preceding row, every same-row and preceding-row contribution to its Laplace equation is zero, leaving the unique below-row neighbor; hence every row vanishes. This argument works over every F_p, including characteristic two.

Let (d=\dim U). Select (d) top-row coordinate functionals whose restrictions to (U) are a basis of (U^*), possible by the injection. Let (J) be their indices and (W) the coordinate subspace on which these coordinates vanish. Then (U\cap W=0) and (dim W=dim A-d), giving (F_p^{V'}=U\oplus W). The symmetric bilinear form with matrix (A) has radical exactly (U). Its restriction to a complement (W) is nondegenerate: if (x\in W) pairs to zero with (W), it also pairs to zero with (U), hence lies in the radical and in (W), so is zero. Thus the principal submatrix on (V'\setminus v_J) is nonsingular over F_p. Its determinant is a coefficient of (f), not divisible by p. Since p was arbitrary, the coefficient vector is primitive over Z.

This argument also includes the case d=0 (the empty subset, whose coefficient is τ itself). It does not need an explicit Smith normal form or identify which primes divide τ.

## 2. Remove all but one port with little loss

Let (L=\lceil\log_2(16m^2)\rceil) and (N=2^L\ge16m^2). Apply the rational specialization lemma proved in K020 (main manuscript §"Remove one variable by a rational specialization" and §"A logarithmic loss per removal") to eliminate ports successively. There is an especially simple reason each current-variable graph stays connected: the transfer matrix between ports oriented from their top vertex to the ground is the corresponding principal block of the inverse reduced weighted Laplacian. For the grid with positive extra root-edge conductances this inverse has strictly positive entries. For completeness, strict positivity follows from the maximum principle applied to the unit positive source and zero boundary at ground; the nonground grid remains connected after deleting one corner. Thus every pair of surviving ports has positive transfer, and no choice of strictly positive conductance can disconnect the transfer graph. This is stronger than the generic neighbor-preservation search in K020.

At a step, write the **primitive** coefficient vector in the chosen variable as the two integer nonnegative slices (U,V). Joint gcd equals one. The slices are linearly independent if at least one other port remains: the two-variable coefficient determinant, including the constant term, is minus a positive multiple of the squared transfer entry between the two ports by the matrix determinant lemma. Thus some two-row minor (Δ≠0) of the pair of vectors exists. For integers (i=N,…,2N−1) form (W_i=NU+iV), with gcd (g_i). As proved in K020,

    ∏_{i=N}^{2N-1} g_i | N^N |Δ| (N-1)! .

For clarity, (g_i\mid N\Delta), and (gcd(g_i,g_j)\mid N(i-j)) by eliminating and using joint primitivity. At each prime choose an index of maximal valuation, apply the first estimate there and the pair estimate for all others; the product of the differences divides ((N-1)!), proving the displayed divisibility.

If (h) denotes the height (largest primitive coefficient) before this step, (|\Delta|le 2h^2). Each specialization, before removing gcd, multiplies height by at most (3N), so throughout at most (s≤m) steps,

    log_2 h <= m + m(L+2).

Since (N\ge16m^2) and (L\ge 4), (1+2\log_2 h\le NL/4) (direct substitution, m≥4). Therefore

    Σ_i log_2 g_i <= (9/4) N L.

All choices are positive, and there are N choices, so one has (log_2 g_i\le(9/4)L), in particular ≤3L. The new unreduced height is at least Nh by nonnegativity; after division by gcd the loss in (log_2 h) is at most (2L). Choose the first qualifying i, an exact finite integer search. Repeat until one port remains. Initial height is at least τ(G_n) by §1, so terminal height is at least

    τ(G_n) 2^{-2L(s-1)}.

For every eliminated variable, realize its conductance (i/N∈[1,2)) by a unit planar network using the previously proved K020 sharp integer-square bound on the rectangle of side lengths N and i. The correspondence between width/height and conductance realizes exactly i/N with the appropriate orientation, and the terminals are cofacial. The cost is at most (2+(17/8)L\le(9/4)L) for (L\ge16); here (n\ge2,m\ge4), so at the very smallest case L can be 8; instead uniformly use (3L), valid for every (L\ge4). This uses a weaker constant and needs no small exception. Insert these unit networks in narrow neighborhoods of the corresponding fan arcs, leaving the last port arc available. The weighted substitution multiplies the response polynomial by a positive scalar determined by the inserted network, independent of the other proposed ports. Primitive coefficients cancel that scalar, as in K020. Ordinary grid vertices and retained terminals remain connected. The final two-terminal graph therefore has at most

    m + 3L(s-1)

unit edges. The last-port endpoints are distinct and cofacial, as witnessed by the unfilled port arc. The last response polynomial is affine in the surviving conductance variable with coefficients equal to the tree and terminal-separating two-forest counts of this final ordinary network (or proportional to that pair before taking primitive content). Its primitive height is exactly (max(T,F)/\gcd(T,F)), the larger reduced integral side. The elementary electrical squared-rectangle correspondence produces a tiling by at most the unit-edge count, since zero-current edges may be omitted.

Thus the entire construction is deterministic and finite using the indicated exact searches; the asymptotic work estimate is about network size, not runtime.

## 3. Asymptotic comparison

The classical square-grid entropy, as already used in K021 and noted by Kenyon, is

    lim_{n→∞} (log τ(G_n))/(2n(n-1)) = 2 Catalan/π,

where log is natural in this line. Because (s=n-1), (L=O(\log n)), the log-height losses and edge additions above are (O(n\log n)=o(m)). The constructed networks give

    H>=limsup (log_2 τ(G_n)-2L(s-1))/(m+3L(s-1))=2 Catalan/(π log 2).

For the other direction fix any primitive rectangle p-by-q with p≤q and a tiling by m squares. Recall K020's amplification: arrange two copies, rotating one and scaling to common height, giving integer aspect (pq:(p^2+q^2)), already coprime since (gcd(p,q)=1). Its larger side is at least (q^2) and the tiling uses 2m squares. Iterate to produce networks with edge counts no more than (2^t m), heights at least (q^{2^t}). In any unit network on M edges, resistance (F/T≤M) by the unit current along a simple terminal path. Thus the primitive height is ≤(Mτ(G)≤M S^M). Apply this to the amplified networks, also bounding (M\le2^t m), take base-two logarithms, divide by (2^t m), and let t→∞. It follows that ((\log_2 q)/m\le\log_2 S) for every original tiling. Taking the supremum proves the claimed H upper.

## Scope and evidence

The new construction resolves a previously missing arithmetic issue: primitive reduced height need not resemble τ for unperturbed finite grids, but a cofacial fan plus sublinear-size positive rational perturbations suffices. It gives an unconditional square-lattice *lower* bound for H and thus the reciprocal *upper* bound for the sharp coefficient c_-. The equality question would follow from the open planar spanning-tree conjecture but is not claimed here. The theorem relies on classical Kirchhoff, the square-grid entropy computation, and the previous K020 port-elimination and sharp integer-square construction. The modular primitivity argument is written and elementary; any finite tests are checks only, not premises or end-to-end Lean verification. AI-assisted research, no novelty priority asserted absent further literature search.
