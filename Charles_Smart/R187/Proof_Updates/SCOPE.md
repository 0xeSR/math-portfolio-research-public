# R187 exact algebra extension

Lean 4.33.0, Std only. Strict compilation (`-DwarningAsError=true`) and independent `leanchecker` both exited zero. The module reports theorem axioms directly; no admitted proposition, no `sorryAx`. Nineteen named theorems.

The new `circle_lattice_exact` proves the principal lattice arithmetic statement of original Lemma 10: for arbitrary Gaussian integer vectors a,b,c,d with c,d satisfying the exact star invariant, and nonzero curvature k = Im(conj(a)b), the set of x satisfying x+q conj(x) in 2k Z[i] equals the full integer span of a and b (q is the curvature-center numerator). This is an arbitrary-input theorem: no finite grid enumeration or conditional index assumption. It follows via exact circle equations, determinant divisibility and Cramer cancellation. The three Gaussian displacement moves and star preservation, original matrix determinants/inverses/Descartes identities and base coordinates are separately proved.

Replay from this directory:

```
lean -DwarningAsError=true -o HexagonalLatticeAlgebra.olean HexagonalLatticeAlgebra.lean
LEAN_PATH="$PWD" leanchecker HexagonalLatticeAlgebra
```

This is not an end-to-end formal proof of Conjecture 1.4. The topological decomposition of a hexagonal tile boundary, nonprimitive refinement, geometric realization of the moves, Descartes circle correspondence over the reals, and final uniqueness/rotational identification are not discharged by this module. The source manuscript retains the complete original written candidate and states the caveat. No external novelty or specialist endorsement is asserted.
