import scripts.DefectSignedSourceMoments
import scripts.DefectSignedWickValuePair
noncomputable section
open MeasureTheory Filter BourgadeHuang GeneralizedBulk GeneralizedBulk.Gaussian GeneralizedBulk.Gaussian.Response GeneralizedBulk.Analysis GeneralizedBulk.Exterior
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedWeightedIntegrability
variable {S I:Type*}[MeasurableSpace S][Countable I]
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm1:Integrable (fun s=>‖(X s).scalar.val.2‖) P)(p:Parameters)
variable (hm:∀n:ℕ,Integrable (fun s=>‖(X s).scalar.val.2‖^n) P)(W:S→ℂ)(hW:AllMoments P W)
local notation "μ" => P.prod (iidLaw (markLaw p.p) I)
local notation "Z" => constructedZ P X hX hm1 p
def torque (v:ℂ × Bool)(z:S × (I→Fin 4→ℝ)):ℂ:=Matrix.trace (signMatrix*Z z.1 v z.2)
include hm hW
theorem linear (v:ℂ × Bool):Integrable (fun z=>W z.1*torque P X hX hm1 p v z) μ:=
 integrable_weighted_linear_trace (PresentedState.measurable_scalar.comp hX) hm (fun x γ=>Z x v γ) signMatrix W
 (constructedZ_conditionalL2 P X hX hm1 p v) hW (constructedZ_joint_measurable P X hX hm1 p v)
theorem pair (v u:ℂ × Bool):Integrable (fun z=>W z.1*(torque P X hX hm1 p v z*torque P X hX hm1 p u z)) μ:=by
 have h(i j:Fin 4):Integrable (fun z:S × (I→Fin 4→ℝ)=>(endpointSign i*endpointSign j)*(W z.1*Z z.1 v z.2 i i*Z z.1 u z.2 j j)) μ:=
   (integrable_weighted_product (PresentedState.measurable_scalar.comp hX) hm _ _ W (constructedZ_conditionalL2 P X hX hm1 p v i i) (constructedZ_conditionalL2 P X hX hm1 p u j j) hW (constructedZ_joint_measurable P X hX hm1 p v i i) (constructedZ_joint_measurable P X hX hm1 p u j j)).const_mul _
 have he(z:S × (I→Fin 4→ℝ)):W z.1*(torque P X hX hm1 p v z*torque P X hX hm1 p u z)=∑i,∑j,(endpointSign i*endpointSign j)*(W z.1*Z z.1 v z.2 i i*Z z.1 u z.2 j j):=by
   rw [torque,torque,trace_sign_mul_trace_sign];simp only [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
 simp only [he];exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>h i j))
theorem drift {w:ℂ}(hw:w.im≠0):Integrable (fun z:S × (I→Fin 4→ℝ)=>W z.1*Marked.dh p (fun s:S=>(X s).scalar) Z w z.1 z.2) μ:=by
 let M:=Marked.markedMatrix p (fun s:S=>(X s).scalar) Z w
 have hM(i j:Fin 4):ConditionalL2 P (iidLaw (markLaw p.p) I) (fun s:S=>(X s).scalar) (fun x γ=>M x γ i j):=ConditionalL2.mean_add p (constructedZ_conditionalL2 P X hX hm1 p (w,false) i j) hw i j
 have mM(i j:Fin 4):AEStronglyMeasurable (fun z:S × (I→Fin 4→ℝ)=>M z.1 z.2 i j) μ:= (mean_entry_aestronglyMeasurable p (PresentedState.measurable_scalar.comp hX) hw i j).fst.add (constructedZ_joint_measurable P X hX hm1 p (w,false) i j)
 have h₁:=integrable_weighted_linear_trace (PresentedState.measurable_scalar.comp hX) hm M GeneralizedSwitching.edgeMatrix W hM hW mM
 have h₂:=integrable_weighted_quadratic_trace (PresentedState.measurable_scalar.comp hX) hm M M signMatrix signMatrix W hM hM hW mM mM
 convert (h₁.const_mul 2).add (h₂.const_mul 2) using 1
 funext z;simp only [Marked.dh,trace_matrixResponse,Pi.add_apply];dsimp only [M];ring
#print axioms linear
#print axioms pair
#print axioms drift
end Vu.DefectSignedWeightedIntegrability
