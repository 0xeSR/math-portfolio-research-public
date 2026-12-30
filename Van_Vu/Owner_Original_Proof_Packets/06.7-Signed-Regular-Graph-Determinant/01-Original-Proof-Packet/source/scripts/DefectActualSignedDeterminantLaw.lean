import scripts.DefectActualSignedSmoothCancellation
import scripts.DefectActualSignedVerticalTests
import scripts.DefectActualJointSignResidual
/-! The normalized law of the signed adjacency determinant for the actual
uniform labeled simple graph of fixed degree. No conditional stochastic
or spectral premise, and no asymptotic independence of sign assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open Vu.DefectUniformGraphEndpoint Vu.DefectSignedCharacteristicSplit Vu.DefectSignedConditionalLaw Vu.DefectActualSignedEndpoint
open scoped Topology Classical
namespace Vu.DefectActualSignedDeterminantLaw
variable (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[hG:∀n,Nonempty (RegularGraph (N n) d)]
include hd hn hi
theorem cancelled (u:ℝ):
 Tendsto (fun n=>∫g,(signMark (detReal g):ℂ)*phase u (realNormalized (N n) d g) ∂regularGraphLaw (N n) d) atTop (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr;intro ε hε
 obtain ⟨Y,hY,hb⟩:=Vu.DefectActualSignedVerticalTests.actual d hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hi (ε/2) (half_pos hε)
 letI:∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d):=hG
 have ht:=Vu.DefectActualSignedSmoothCancellation.actual N d hd hn hi u Y hY
 filter_upwards [hb Y hY.le le_rfl,(Metric.tendsto_nhds.mp ht) (ε/2) (half_pos hε)] with n hc hs
 have h:=hc (fun g=>phase u (realNormalized (N n) d g)) (fun g=>(Vu.DefectLevyBridge.phase_norm u _).le)
 rw [dist_zero_right] at hs ⊢
 have triangle (x y:ℂ):‖x‖≤‖x-y‖+‖y‖:=by calc
   ‖x‖=‖(x-y)+y‖:=by rw [sub_add_cancel]
   _≤_:=norm_add_le _ _
 have hl:=triangle (∫g,(signMark (detReal g):ℂ)*phase u (realNormalized (N n) d g) ∂regularGraphLaw (N n) d) (∫g,Vu.DefectActualSignedVerticalBoundary.smoothPhase g Y*phase u (realNormalized (N n) d g) ∂regularGraphLaw (N n) d)
 exact hl.trans_lt ((add_lt_add h hs).trans_eq (by ring))
theorem signed:
 Tendsto (fun n=>(regularGraphLaw (N n) d).real (positive (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
 Tendsto (fun n=>(regularGraphLaw (N n) d).real (negative (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
 Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (positive (N n) d) (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
 Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (negative (N n) d) (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal):=
 Vu.DefectActualJointSignResidual.signed N d hd hn hi (cancelled N d hd hn hi)
#print axioms cancelled
#print axioms signed
end Vu.DefectActualSignedDeterminantLaw
