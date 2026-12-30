import SmartNetworkLiteralCriterion
open Lean.Grind SmartTight SmartNetwork SmartNetworkDirichletMatrix SmartNetworkDirichletGraph
set_option linter.unusedSectionVars false
namespace SmartNetworkInteriorMatrix
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
variable {n m:Nat}(G:Network (K:=K) n m)
variable (hw:∀e,0<G.weight e)(hc:∀i,∃j,G.bdry j∧Reach G i j)

theorem inverse_boundary_row (i j:Fin n)(hi:G.bdry i):
    dirichletInverse G hw hc i j=unit i j := by
  have h:=col_spec (graphSPD G hw hc) j (unit i)
  rw [graphSPD_boundary_eval G hw hc _ i hi] at h
  exact h

theorem inverse_interior_bdry_zero (i j:Fin n)(hi:¬G.bdry i)(hj:G.bdry j):
    dirichletInverse G hw hc i j=0 := by
  unfold dirichletInverse
  rw [matrixInverse_symm]
  change dirichletInverse G hw hc j i=0
  rw [inverse_boundary_row G hw hc j i hj]
  have he:i≠j:=fun h=>hi (h ▸ hj)
  simp [unit,he]

/-- Finite sum over the actual interior vertices, represented by a zero
mask on boundary indices; exactly the ordinary interior matrix product. -/
noncomputable def interiorProduct (A B:Mat (K:=K) n)(i j:Fin n):K:=by
  classical
  exact sumV (fun k=>if G.bdry k then 0 else A i k*B k j)

theorem actual_interior_inverse_right (i j:Fin n)(hi:¬G.bdry i)(_hj:¬G.bdry j):
    interiorProduct G (dirichlet G hw hc) (dirichletInverse G hw hc) i j=unit i j := by
  have h:=congrFun (congrFun (dirichlet_two_sided G hw hc).1 i) j
  change sumV (fun k=>dirichlet G hw hc i k*dirichletInverse G hw hc k j)=unit i j at h
  rw [←h]
  classical
  unfold interiorProduct
  congr 1
  funext k
  by_cases hk:G.bdry k
  · rw [if_pos hk,dirichlet_interior_bdry_zero G hw hc i k hi hk];grind
  · rw [if_neg hk]

theorem actual_interior_inverse_left (i j:Fin n)(hi:¬G.bdry i)(_hj:¬G.bdry j):
    interiorProduct G (dirichletInverse G hw hc) (dirichlet G hw hc) i j=unit i j := by
  have h:=congrFun (congrFun (dirichlet_two_sided G hw hc).2 i) j
  change sumV (fun k=>dirichletInverse G hw hc i k*dirichlet G hw hc k j)=unit i j at h
  rw [←h]
  classical
  unfold interiorProduct
  congr 1
  funext k
  by_cases hk:G.bdry k
  · rw [if_pos hk,inverse_interior_bdry_zero G hw hc i k hi hk];grind
  · rw [if_neg hk]

theorem weighted_interior_laplacian_entry (i j:Fin n)(hi:¬G.bdry i)(hj:¬G.bdry j):
    dirichlet G hw hc i j=sumV (fun e=>G.weight e*
      (unit i (G.src e)-unit i (G.dst e))*(unit j (G.src e)-unit j (G.dst e))) :=
  dirichlet_interior_entry G hw hc i j hi hj

/-- Restriction to the literal interior vertices is the weighted
Dirichlet Laplacian, and its corresponding inverse block has both
inverse products over the interior index set. -/
theorem interior_dirichlet_exact :
    (∀i j,¬G.bdry i→¬G.bdry j→dirichlet G hw hc i j=
      sumV (fun e=>G.weight e*(unit i (G.src e)-unit i (G.dst e))*(unit j (G.src e)-unit j (G.dst e)))) ∧
    (∀i j,¬G.bdry i→¬G.bdry j→
      interiorProduct G (dirichlet G hw hc) (dirichletInverse G hw hc) i j=unit i j∧
      interiorProduct G (dirichletInverse G hw hc) (dirichlet G hw hc) i j=unit i j) :=
  ⟨weighted_interior_laplacian_entry G hw hc,
    fun i j hi hj=>⟨actual_interior_inverse_right G hw hc i j hi hj,
    actual_interior_inverse_left G hw hc i j hi hj⟩⟩

#print axioms interior_dirichlet_exact
end SmartNetworkInteriorMatrix
