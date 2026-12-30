# Q30 follow-up: propagation through the open zero-source region

**Status: partial; full source comparison remains unresolved.** Source: Armstrong–Smart, arXiv:0906.2871 §7 OP7.1, normalized infinity Laplacian, arbitrary continuous nonnegative source. This result concerns actual continuous viscosity sub/supersolutions; it imposes no regularity on the source zero set. The topological argument uses the known homogeneous infinity comparison theorem, not any unverified source-containing comparison theorem.

## Proposition: contact continua reach the boundary of the zero-source region

Let Ω be bounded and open, f≥0 continuous, W,w continuous on closure, and suppose W≤w everywhere and W<w on ∂Ω. Assume W is a viscosity subsolution of -Δ∞^N W≤f, w is a supersolution of -Δ∞^N w≥s f for s>1, and set K={W=w}. K is compact in Ω. Put Z={f=0}, relative to Ω. Then:
1. Every connected component of K must intersect Ω\int_Ω Z. If, in addition, K⊂Z (as supplied by the archived strict-contact-at-positive-source theorem for such pairs), every component must meet the relative boundary ∂_Ω Z.
2. More locally, if z∈K and the closed ball B̄_r(z) is contained in int_Ω Z, then the connected component of K∩B̄_r(z) containing z intersects ∂B_r(z). Consequently, there is a compact connected set of actual contacts from z to the sphere. This is a genuine topological propagation through any open homogeneous region, but does not assert rectifiability.

### Proof

For (1), suppose a connected component C of K is contained in int_Ω Z. The compact metric space K has coincident components and quasicomponents. Thus for each point y∈K\int_Ω Z there is a subset of K that is both open and closed in K, contains C, and excludes y. Compactness of K\int_Ω Z gives a finite intersection A of these clopen sets, containing C and disjoint from K\int_Ω Z. In the case that the latter set is empty, take A=K. The disjoint compact sets A and K\A have positive distance when the latter is nonempty. Also A is compact in the open set int_Ω Z. Choose a sufficiently small positive ρ so that O={x:dist(x,A)<ρ} has closure inside int_Ω Z and boundary disjoint from K. There is a positive minimum gap w-W on the compact boundary of O. Subtract half that gap from w. Throughout O both functions are homogeneous infinity sub-/supersolutions, since f=0, and subtraction of a constant preserves the supersolution property. The known homogeneous comparison theorem yields W≤w−δ throughout O. This contradicts equality on A.

For (2), replace K by the compact set K∩B̄_r(z), and replace the excluded set K\int_Ω Z by K∩∂B_r(z). If the component of z misses the sphere, choose a clopen subset A of K∩B̄_r(z) containing z and disjoint from that sphere. Choose its distance neighborhood O with closure in B_r(z) and boundary disjoint from K∩B̄_r(z), hence from K. Apply the same homogeneous comparison argument, contradiction.

Since any connected set linking z to the radius-r sphere has diameter at least r, its Hausdorff 1-content is at least r by projection onto the radial distance map (which is 1-Lipschitz); no smooth curve is inferred.

## Exact obstruction remaining

The result pushes compact maximizing contacts through interiors of Z, so any counterexample must carry contact at the relative boundary of Z. For nowhere-dense zero sets, it is vacuous. At such boundary points, the earlier concave strictification and quartic doubling argument still forces simultaneous vanishing source and approximating lower-test gradients. Homogeneous comparison cannot be used on a neighborhood crossing the zero-set boundary, and continuity alone does not relate the size of f there to the strict contact gap on its neighborhood boundary. The archived natural-growth argument for a common contact (equations 17–18, infinity_curves.pdf) bounds gap growth by r² sup f, but does not lower-bound it or provide source comparability needed by its blow-up argument.

A stronger propagation along generalized gradient descent would require controlling the normalized directions as the common gradients tend to zero. The standard quartic doubling theorem only controls direction when the common gradient is nonzero; at zero it has distinct upper/lower eigenvalue envelopes. A local scalar concave strictification cannot force positive operator margin at a point where both the source and all lower-test gradients vanish. No rigorous proof or counterexample under arbitrary continuous forcing has been found.

Literature: Armstrong–Smart source https://arxiv.org/pdf/0906.2871 (strict sign, homogeneous and discrete comparison separately); archival Q30 source geometry drafts already handle many lower-dimensional/structured zero sets. This topological necessary condition is compatible with them and has no novelty/priority assertion. No new end-to-end Lean PDE result claimed.
