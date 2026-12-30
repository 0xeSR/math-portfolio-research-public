import SmartNetworkDirichletMatrix
open Lean.Grind SmartTight SmartNetwork SmartNetworkDirichletMatrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace SmartNetworkDirichletGraph
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
variable {n m:Nat}(G:Network (K:=K) n m)

theorem unit_symm (i j:Fin n):unit (K:=K) i j=unit j i:=by
  unfold unit
  by_cases h:i=j
  · subst j;rfl
  · simp [h,Ne.symm h]

theorem dot_unit (x:Vec (K:=K) n)(i:Fin n):dot x (unit i)=x i := by
  have h:=linear_coordinates (evalF i) x
  change x i=sumV (fun j=>x j*unit j i) at h
  unfold dot
  rw [h]
  congr 1
  funext j
  rw [unit_symm i j]

theorem inner_unit_boundary (i:Fin n)(hi:G.bdry i):
    innerPart G (unit i)=fun _=>0 := by
  classical
  funext j
  by_cases h:j=i
  · subst j;simp [innerPart,hi]
  · by_cases hb:G.bdry j <;> simp [innerPart,hb,unit,h]

theorem boundary_unit_boundary (i:Fin n)(hi:G.bdry i):
    boundaryPart G (unit i)=unit i := by
  classical
  funext j
  by_cases h:j=i
  · subst j;simp [boundaryPart,hi]
  · by_cases hb:G.bdry j <;> simp [boundaryPart,hb,unit,h]

theorem unit_zeroBd (i:Fin n)(hi:¬G.bdry i):zeroBd G (unit i) := by
  intro j hj
  have he:j≠i:=fun he=>hi (he ▸ hj)
  simp [unit,he]

theorem bil_right_zero (x:Vec (K:=K) n):bil G x (fun _=>0)=0 := by
  unfold bil
  have h:(fun e:Fin m=>G.weight e*(x (G.src e)-x (G.dst e))*((0:K)-0))=(fun _=>0):=by
    funext e;grind
  rw [h,sumV_zero]

variable (hw:∀e,0<G.weight e)(hc:∀i,∃j,G.bdry j∧Reach G i j)

noncomputable def dirichlet :Mat (K:=K) n:=matrixOf (graphSPD G hw hc)
noncomputable def dirichletInverse :Mat (K:=K) n:=matrixInverse (graphSPD G hw hc)

theorem dirichlet_two_sided :
    matProduct (dirichlet G hw hc) (dirichletInverse G hw hc)=identity ∧
    matProduct (dirichletInverse G hw hc) (dirichlet G hw hc)=identity :=
  ⟨matrixInverse_right _,matrixInverse_left _⟩

theorem graphSPD_boundary_eval (x:Vec (K:=K) n)(i:Fin n)(hi:G.bdry i):
    (graphSPD G hw hc).B x (unit i)=x i := by
  change bil G (innerPart G x) (innerPart G (unit i))+dot (boundaryPart G x) (boundaryPart G (unit i))=x i
  rw [inner_unit_boundary G i hi,boundary_unit_boundary G i hi,bil_right_zero,dot_unit]
  classical
  unfold boundaryPart
  rw [if_pos hi]
  grind

theorem dirichlet_boundary_row (i j:Fin n)(hi:G.bdry i):
    dirichlet G hw hc i j=unit i j := by
  unfold dirichlet matrixOf
  rw [(graphSPD G hw hc).symm,graphSPD_boundary_eval G hw hc (unit j) i hi,unit_symm]

theorem dirichlet_interior_bdry_zero (i j:Fin n)(hi:¬G.bdry i)(hj:G.bdry j):
    dirichlet G hw hc i j=0 := by
  unfold dirichlet
  rw [matrixOf_symm]
  change dirichlet G hw hc j i=0
  rw [dirichlet_boundary_row G hw hc j i hj]
  have h:i≠j:=fun e=>hi (e ▸ hj)
  simp [unit,h]

theorem dirichlet_interior_entry (i j:Fin n)(hi:¬G.bdry i)(hj:¬G.bdry j):
    dirichlet G hw hc i j=bil G (unit i) (unit j) := by
  unfold dirichlet matrixOf
  change bil G (innerPart G (unit i)) (innerPart G (unit j))+
    dot (boundaryPart G (unit i)) (boundaryPart G (unit j))=bil G (unit i) (unit j)
  rw [inner_id G _ (unit_zeroBd G i hi),inner_id G _ (unit_zeroBd G j hj),
    boundary_zero G _ (unit_zeroBd G j hj),dot_zeros]
  grind

theorem inverse_interior_column_green (p:Fin n)(hp:¬G.bdry p):
    green G p (fun i=>dirichletInverse G hw hc i p) := by
  let A:=graphSPD G hw hc
  let x:=col A p
  have hz:zeroBd G x:=by
    intro i hi
    have h:=col_spec A p (unit i)
    change (graphSPD G hw hc).B x (unit i)=unit i p at h
    rw [graphSPD_boundary_eval G hw hc x i hi] at h
    have he:p≠i:=fun e=>hp (e ▸ hi)
    simpa [unit,he] using h
  change green G p x
  refine ⟨hz,?_⟩
  intro w hwb
  have h:=col_spec A p w
  change bil G (innerPart G x) (innerPart G w)+dot (boundaryPart G x) (boundaryPart G w)=w p at h
  rw [inner_id G _ hz,inner_id G _ hwb,boundary_zero G _ hwb,dot_zeros] at h
  grind

theorem inverse_diagonal_positive (p:Fin n)(hp:¬G.bdry p):
    0<dirichletInverse G hw hc p p :=
  green_pos G (fun e=>by have:=hw e;grind) (connected_definite G hw hc) p hp (fun i=>dirichletInverse G hw hc i p)
    (inverse_interior_column_green G hw hc p hp)

/-- Exact finite matrix representation: the full vertex-indexed padded
Dirichlet matrix has identity on boundary rows, zero mixed blocks and
weighted interior Laplacian. Its inverse interior columns are Green
solutions and all interior diagonal entries are positive. -/
theorem literal_dirichlet_matrix :
    (∀i j,G.bdry i→dirichlet G hw hc i j=unit i j) ∧
    (∀i j,¬G.bdry i→G.bdry j→dirichlet G hw hc i j=0) ∧
    (∀i j,¬G.bdry i→¬G.bdry j→dirichlet G hw hc i j=bil G (unit i) (unit j)) ∧
    (matProduct (dirichlet G hw hc) (dirichletInverse G hw hc)=identity) ∧
    (matProduct (dirichletInverse G hw hc) (dirichlet G hw hc)=identity) ∧
    (∀p,¬G.bdry p→green G p (fun i=>dirichletInverse G hw hc i p)∧
      0<dirichletInverse G hw hc p p) :=
  ⟨dirichlet_boundary_row G hw hc,dirichlet_interior_bdry_zero G hw hc,
    dirichlet_interior_entry G hw hc,(dirichlet_two_sided G hw hc).1,
    (dirichlet_two_sided G hw hc).2,
    fun p hp=>⟨inverse_interior_column_green G hw hc p hp,inverse_diagonal_positive G hw hc p hp⟩⟩

#print axioms literal_dirichlet_matrix
end SmartNetworkDirichletGraph
