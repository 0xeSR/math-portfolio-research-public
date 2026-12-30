import scripts.DefectAlternateNumeratorPolynomial
import scripts.DefectActualThreeCompletions
import scripts.DefectActualCappedEdgeMoment
/-! On an actual switch, represent the nonlinear numerator attached to
the new 1--4 edge as the explicit rational function of the *old* iid
edge compression. No independent-copy or abstract Schur premise. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualThreeCompletions Vu.DefectActualAlternateNumerator Vu.DefectAlternateNumeratorPolynomial
namespace Vu.DefectActualAlternateCoordinates
variable {N d:ℕ}
def newEdge (s:Proposal N d) (h:Admissible s):OrientedEdge (switchedGraph s h):=
  ⟨a s,⟨e s,(h.adj_a _).2 (Or.inr rfl)⟩⟩
def v2 (s:Proposal N d):Fin 2→Fin N:=![a s,e s]
def coords (s:Proposal N d) (η:ℝ):Fin 10→ℂ:=
  let R:=(shifted (graphOf s) η)⁻¹
  ![R (a s) (a s),R (b s) (b s),R (a s) (b s),R (c s) (c s),R (e s) (e s),R (c s) (e s),
    R (a s) (c s),R (b s) (e s),R (a s) (e s),R (b s) (c s)]
theorem coordinates (s:Proposal N d) (η:ℝ):
    let z:=coords s η
    ((shifted (graphOf s) η)⁻¹).submatrix (site s) (site s)=K (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9):=by
  intro z;ext i j;fin_cases i <;> fin_cases j <;> first | rfl | exact shifted_inverse_symmetric (graphOf s) η _ _
theorem select_basis {U:Type*} (f:U→Fin N)(i:Fin N)(k:U):select f i k=basis (f k) i:=by
  unfold select basis;by_cases h:i=f k
  · simp only [if_pos h]
  · simp only [if_neg h]
set_option maxRecDepth 4000 in
theorem plus (s:Proposal N d):patch (site s) (changeEdge 1)=simpleU s*simpleV s:=by
  ext i j
  rw [simpleU,simpleV,updateUV_entry]
  simp [patch,select_basis,changeEdge,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,site,difference]
  ring
set_option maxRecDepth 4000 in
theorem minus (s:Proposal N d):
    patch (site s) (changeEdge (-1))=patch (site s) (changeEdge 1)+patch (v2 s) signChange:=by
  ext i j
  simp [patch,select_basis,changeEdge,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,site,v2,signChange]
  ring
theorem actual (s:Proposal N d) (h:Admissible s) (η:ℝ) (hη:0<η):
    let z:=coords s η
    ((shifted (switchedGraph s h) η).det/(shifted (graphOf s) η).det)*cavityNumerator (switchedGraph s h) η (newEdge s h)=
    numerator (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9):=by
  intro z
  let M:=shifted (graphOf s) η;let M':=shifted (switchedGraph s h) η
  have hM:=shifted_det_nonzero (graphOf s) η hη
  have hplus:M+patch (site s) (changeEdge 1)=M':=by rw [plus];exact (actual_shift_switch s h η).symm
  have hminus:M+patch (site s) (changeEdge (-1))=M'+patch (v2 s) signChange:=by rw [minus,←add_assoc,hplus]
  have hp:=ratio M (site s) (changeEdge 1) hM
  have hn:=ratio M (site s) (changeEdge (-1)) hM
  rw [hplus,coordinates s η] at hp
  rw [hminus,coordinates s η] at hn
  have hh:=relative (switchedGraph s h) (graphOf s) η hη (newEdge s h)
  change 4*(M'.det/M.det)*cavityNumerator (switchedGraph s h) η (newEdge s h)=M'.det/M.det-(M'+patch (v2 s) signChange).det/M.det at hh
  rw [hp,hn,exact_numerator] at hh
  rw [←hp] at hh
  change (M'.det/M.det)*cavityNumerator (switchedGraph s h) η (newEdge s h)=_
  dsimp only [z];linear_combination hh/4
#print axioms coordinates
#print axioms plus
#print axioms minus
#print axioms actual
end Vu.DefectActualAlternateCoordinates
