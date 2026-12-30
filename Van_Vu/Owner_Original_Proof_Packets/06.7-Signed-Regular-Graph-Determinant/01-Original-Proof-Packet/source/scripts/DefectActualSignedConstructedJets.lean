import scripts.DefectActualSignedRawField
import scripts.DefectSignedMarkedJetTransfer
import GeneralizedBulk.Gaussian.RawAnalytic
/-! Literal jointly measurable complex scalar/matrix functions and their
spectral derivatives for every presented, correlated marked base. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External GeneralizedBulk.Exterior
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectActualSignedWindowField
open scoped Topology BigOperators Classical
namespace Vu.DefectActualSignedConstructedJets
variable {S I:Type*}[MeasurableSpace S][Countable I]
variable (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(p:Parameters)
def Z (z:S × (I→Fin 4→ℝ))(u:ℂ):RawComplexCoordinate→ℂ:=
 if hu:u.im=0 then 0 else rawComplexCoordinate (anchoredNevanlinna (X z.1).scalar u,constructedMatrix π X hX hm p z ⟨u,hu⟩)
def L (z:S × (I→Fin 4→ℝ))(u:ℂ):RawComplexCoordinate→ℂ:=
 if hu:u.im=0 then 0 else rawComplexCoordinate (anchoredDerivative (X z.1).scalar u,constructedDerivative π X hX hm p z ⟨u,hu⟩)
theorem mZ(u:ℂ):Measurable (fun z=>Z π X hX hm p z u):=by
 by_cases hu:u.im=0
 · simp only [Z,hu,↓reduceDIte];exact measurable_const
 · simp only [Z,hu,↓reduceDIte];apply measurable_pi_lambda;intro j;cases j with
   | inl a=>exact measurable_constructedScalar X hX ⟨u,hu⟩
   | inr ij=>exact (show Continuous (fun A:EndpointMatrix=>A ij.1 ij.2) from (continuous_apply ij.2).comp (continuous_apply ij.1)).measurable.comp (measurable_constructedMatrix π X hX hm p ⟨u,hu⟩)
theorem mL(u:ℂ):Measurable (fun z=>L π X hX hm p z u):=by
 by_cases hu:u.im=0
 · simp only [L,hu,↓reduceDIte];exact measurable_const
 · simp only [L,hu,↓reduceDIte];apply measurable_pi_lambda;intro j;cases j with
   | inl a=>exact ((continuous_anchoredDerivative hu).measurable.comp (PresentedState.measurable_scalar.comp hX)).comp measurable_fst
   | inr ij=>exact (show Continuous (fun A:EndpointMatrix=>A ij.1 ij.2) from (continuous_apply ij.2).comp (continuous_apply ij.1)).measurable.comp (measurable_constructedDerivative π X hX hm p ⟨u,hu⟩)
theorem deriv:∀ᵐ z ∂π.prod (iidLaw (markLaw p.p) I),∀w:ℂ,w.im≠0→∀j:RawComplexCoordinate,
 HasDerivAt (fun u=>Z π X hX hm p z u j) (L π X hX hm p z w j) w:=by
 filter_upwards [hasDerivAt_constructedMatrix_ae π X hX hm p] with z hz
 intro w hw j
 have he:∀ᶠ u in 𝓝 w,u.im≠0:=(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hw
 cases j with
 | inl a=>
   simp only [L,hw,↓reduceDIte];apply (hasDerivAt_anchoredNevanlinna (X z.1).scalar hw).congr_of_eventuallyEq
   filter_upwards [he] with u hu;simp only [Z,hu,↓reduceDIte];rfl
 | inr ij=>
   simp only [L,hw,↓reduceDIte];apply (hz ij.1 ij.2 w hw).congr_of_eventuallyEq
   filter_upwards [he] with u hu;simp only [Z,hu,↓reduceDIte];rfl
#print axioms deriv
end Vu.DefectActualSignedConstructedJets
