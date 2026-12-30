import scripts.DefectActualAlternateCoordinates
import scripts.DefectActualConditionalAlternateJet
/-! The genuine switched graph cavity numerator equals N/D from the
base's ten centered coordinates. The identity is valid on every
admissible proposal, without a local law or small-error hypothesis. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualAlternateCoordinates Vu.DefectActualConditionalAlternateJet Vu.DefectAlternateNumeratorJet
 Vu.DefectActualCappedEdgeMoment Vu.DefectActualWeightedCross
namespace Vu.DefectActualAlternateRational
variable {N d:ℕ}
def secondEdge (s:Proposal N d):OrientedEdge (graphOf s):=((proposalEquiv N d) s).2.2
def dev (s:Proposal N d) (η:ℝ) (m p:ℂ):X:=marks (graphOf s) η m p (firstEdge s) (secondEdge s)
def tree (m p:ℂ):X:=![m,m,p,m,m,p,0,0,0,0]
theorem entries (s:Proposal N d) (η:ℝ) (m p:ℂ):dev s η m p=coords s η-tree m p:=by
  funext i;fin_cases i <;> first | rfl | simp [dev,marks,C,coords,tree,secondEdge,firstEdge,site,Pi.sub_apply,sub_zero]
  all_goals rfl
def D (z:X):ℂ:=(1-z 2-z 5+z 8+z 9)^2-(z 0+z 3-2*z 6)*(z 1+z 4-2*z 7)
def Q (z:X):ℂ:=Vu.DefectAlternateNumeratorPolynomial.numerator (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)
theorem evaluated (z:X) (m p:ℂ):num m p 1 (z-tree m p)=Q z ∧ den m p 1 (z-tree m p)=D z:=by
  simp [num,den,tree,D,Q,Pi.sub_apply]
theorem denominator (s:Proposal N d) (h:Admissible s) (η:ℝ) (hη:0<η):
    D (coords s η)=(shifted (switchedGraph s h) η).det/(shifted (graphOf s) η).det:=by
  have hD:=actual_switch_det_polynomial s η
  change (forwardCompression s η).det=D (coords s η) at hD
  rw [←hD,actual_shift_switch s h η]
  have hM:=shifted_det_nonzero (graphOf s) η hη
  exact (Vu.DefectDeterminantRatio.det_ratio _ _ (simpleU s) (simpleV s)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)) hM).symm
theorem actual (s:Proposal N d) (h:Admissible s) (η:ℝ) (hη:0<η) (m p:ℂ):
    cavityNumerator (switchedGraph s h) η (newEdge s h)=num m p 1 (dev s η m p)/den m p 1 (dev s η m p):=by
  rw [entries,(evaluated (coords s η) m p).1,(evaluated (coords s η) m p).2,denominator s h η hη]
  apply (eq_div_iff (div_ne_zero (shifted_det_nonzero _ _ hη) (shifted_det_nonzero _ _ hη))).mpr
  rw [mul_comm]
  exact Vu.DefectActualAlternateCoordinates.actual s h η hη
#print axioms entries
#print axioms evaluated
#print axioms denominator
#print axioms actual
end Vu.DefectActualAlternateRational
