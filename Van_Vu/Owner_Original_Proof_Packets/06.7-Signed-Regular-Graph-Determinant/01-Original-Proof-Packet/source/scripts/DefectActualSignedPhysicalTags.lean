import scripts.DefectActualSignedExteriorFiniteLaw
import scripts.DefectActualSignedSwitchWeakLimit
import scripts.DefectActualSignedVerticalBoundary
/-! Identify the actual physical graph marks and raw exterior observations
with the switch-stationary bundle, at a fixed microscopic nonreal anchor. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Gaussian GeneralizedBulk.Analysis GeneralizedBulk.External GeneralizedBulk.Exterior
open Vu.DefectActualSignedWindowField Vu.DefectChargedPhase Vu.DefectActualSignedSwitchWeakLimit Vu.DefectActualMicroscopicTransfer
open scoped Topology Classical
namespace Vu.DefectActualSignedPhysicalTags
variable {N d:ℕ}
def hpar (hn:0<N)(hd:3≤d)(a:GraphNonreal):GraphNonreal:=microscopicParameter N hn 0 (p0 d hd).scale (p0 d hd).scale_pos a
def tags (hn:0<N)(hd:3≤d)(u:ℝ)(a:GraphNonreal)(G:RegularGraph N d):ℂ × ℂ:=
 (unitPhase ((G.val.adjMatrix ℂ-(hpar hn hd a).val • 1).det),Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized N d G))
theorem bound (hn:0<N)(hd:3≤d)(u:ℝ)(a:GraphNonreal)(G:RegularGraph N d):‖tags hn hd u a G‖≤1:=by
 have hf:IsUnit (G.val.adjMatrix ℂ-(hpar hn hd a).val • 1):=hermitian_shift_isUnit _ (graphAdjacency_isHermitian _) _ (hpar hn hd a).property
 exact (show max _ _ ≤1 from max_le (le_of_eq (unitPhase_norm (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hf)))) (le_of_eq (Vu.DefectLevyBridge.phase_norm u _)))
def vertical (Y:ℝ)(hy:0<Y):GraphNonreal:=⟨(Y:ℂ)*Complex.I,by simpa using hy.ne'⟩
theorem vertical_eq (hn:0<N)(hd:3≤d)(u Y:ℝ)(hY:0<Y)(G:RegularGraph N d):
 (tags hn hd u (vertical Y hY) G).1=Vu.DefectActualSignedVerticalBoundary.smoothPhase G Y:=by
 unfold tags Vu.DefectActualSignedVerticalBoundary.smoothPhase hpar microscopicParameter
 simp only [Complex.ofReal_zero,zero_add,vertical,scale,microscopicStep,microHeight,microScale,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv]
 congr 3 <;> ring
theorem source_eq {V:Type*}[Fintype V](hn:0<N)(hd:3≤d)(u:ℝ)(w:V→GraphNonreal)(j:V):
 Vu.DefectActualSignedExteriorFiniteLaw.source hn (p0 d hd) w j (tags hn hd u (w j))=bundle hn hd u (hpar hn hd (w j)).val (finiteValueEvaluation w):=by
 funext s;apply Prod.ext
 · rfl
 · change finiteValueEvaluation w (microscopicEdgePairExterior hn 0 (p0 d hd).scale 0 (p0 d hd).scale_pos s)=_
   simp only [scale];rfl
#print axioms bound
#print axioms vertical_eq
#print axioms source_eq
end Vu.DefectActualSignedPhysicalTags
