import scripts.CompressedGreenUpdate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
/-! Exact uniform noncommutative Taylor remainder for the finite Woodbury
map, under the actual operator norm of the finite compression. In particular
the first-order and second-order errors contain two and three factors of
the inter-group cross perturbation, respectively, *even when individual
diagonal blocks vary*. No unspecified infinite analytic expansion. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace Vu.DefectActualCavityJet
open Vu.CompressedGreenUpdate
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat:=Matrix I I ℂ
def L (K C : Mat (I:=I)):= (1+K*C)⁻¹
def R (K C : Mat (I:=I)):= (1+C*K)⁻¹
theorem inverse_step (K E C : Mat (I:=I)) (h : IsUnit (1+K*C)) (h' : IsUnit (1+(K+E)*C)) :
    L (K+E) C=L K C-L K C*E*C*L (K+E) C := by
  have hnew : (1+(K+E)*C)*L (K+E) C=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h')
  have hold : L K C*(1+K*C)=1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have hs : (1+(K+E)*C)=(1+K*C)+E*C := by noncomm_ring
  have he := congrArg (fun Z:Mat (I:=I)=>L K C*Z) hnew
  change L K C*((1+(K+E)*C)*L (K+E) C)=L K C*1 at he
  rw [←Matrix.mul_assoc,hs,Matrix.mul_add,hold,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one] at he
  rw [Matrix.mul_assoc (L K C) E C]
  exact eq_sub_of_add_eq he

theorem exact_first_jet (K E C : Mat (I:=I)) (h : IsUnit (1+K*C)) (h' : IsUnit (1+(K+E)*C)) :
    updateMap (K+E) C-updateMap K C-L K C*E*R K C =
        -(L K C*E*C*L (K+E) C*E*R K C) := by
  rw [updateMap_difference (K+E) K C h' h,add_sub_cancel_left]
  change L (K+E) C*E*R K C-L K C*E*R K C=_
  nth_rw 1 [inverse_step K E C h h']
  noncomm_ring

theorem exact_second_jet (K E C : Mat (I:=I)) (h : IsUnit (1+K*C)) (h' : IsUnit (1+(K+E)*C)) :
    updateMap (K+E) C-updateMap K C-L K C*E*R K C+
      L K C*E*C*L K C*E*R K C = L K C*E*C*L K C*E*C*L (K+E) C*E*R K C := by
  rw [exact_first_jet K E C h h']
  nth_rw 1 [inverse_step K E C h h']
  noncomm_ring

theorem first_jet_norm (K E C : Mat (I:=I)) (h : IsUnit (1+K*C)) (h' : IsUnit (1+(K+E)*C)) :
    ‖updateMap (K+E) C-updateMap K C-L K C*E*R K C‖ ≤
      (‖L K C‖*‖C‖*‖L (K+E) C‖*‖R K C‖)*‖E‖^2 := by
  rw [exact_first_jet K E C h h',norm_neg]
  have hh:=List.norm_prod_le' (l:=[L K C,E,C,L (K+E) C,E,R K C]) (by simp)
  simp only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,←mul_assoc] at hh
  exact hh.trans_eq (by ring)

theorem second_jet_norm (K E C : Mat (I:=I)) (h : IsUnit (1+K*C)) (h' : IsUnit (1+(K+E)*C)) :
    ‖updateMap (K+E) C-updateMap K C-L K C*E*R K C+
      L K C*E*C*L K C*E*R K C‖ ≤
      (‖L K C‖^2*‖C‖^2*‖L (K+E) C‖*‖R K C‖)*‖E‖^3 := by
  rw [exact_second_jet K E C h h']
  have hh:=List.norm_prod_le' (l:=[L K C,E,C,L K C,E,C,L (K+E) C,E,R K C]) (by simp)
  simp only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,←mul_assoc] at hh
  exact hh.trans_eq (by ring)
#print axioms inverse_step
#print axioms exact_first_jet
#print axioms exact_second_jet
#print axioms first_jet_norm
#print axioms second_jet_norm
end Vu.DefectActualCavityJet
