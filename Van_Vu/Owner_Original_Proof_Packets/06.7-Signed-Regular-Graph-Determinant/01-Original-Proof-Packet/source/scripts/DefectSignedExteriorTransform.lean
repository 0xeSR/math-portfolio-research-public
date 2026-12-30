import scripts.DefectActualSignedRawJets
import scripts.DefectActualSignedExteriorJoint
import GeneralizedBulk.Graph.ExteriorJetConvergence
/-! Map retaining full exterior phase and magnitude Fourier mark when the
physical raw graph jet tends to a sign-definite Gaussian limiting jet. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior GeneralizedBulk.Analysis GeneralizedBulk.External
open Vu.DefectChargedPhase
open scoped Topology BigOperators Classical
namespace Vu.DefectSignedExteriorTransform
variable {V:Type*}[Fintype V]
def obs(j:V)(z:(ℂ × ℂ) × FiniteRawJet V):(ℂ × ℂ) × (V→RawValue):=
 ((z.1.2,z.1.1*unitPhase (finiteRawJetMatrix z.2 j false).det),finiteJetExterior z.2)
theorem mph:Measurable unitPhase:=by unfold unitPhase;exact measurable_norm.inv.smul measurable_id
theorem cph{a:ℂ}(ha:a≠0):ContinuousAt unitPhase a:=by unfold unitPhase;exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr ha)).smul continuousAt_id
theorem mobs(j:V):Measurable (obs j):=by
 have hp:Measurable (fun z:(ℂ × ℂ) × FiniteRawJet V=>unitPhase (finiteRawJetMatrix z.2 j false).det):=mph.comp (((continuous_finiteRawJetMatrix j false).matrix_det.comp continuous_snd).measurable)
 exact ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).mul hp)).prodMk (measurable_finiteJetExterior.comp measurable_snd)
theorem cobs(j:V)(z:(ℂ × ℂ) × FiniteRawJet V)(hu:∀i,IsUnit (finiteRawJetMatrix z.2 i false)):ContinuousAt (obs j) z:=by
 have he:ContinuousAt (fun z:(ℂ × ℂ) × FiniteRawJet V=>unitPhase (finiteRawJetMatrix z.2 j false).det) z:=(cph (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hu j)))).comp (f:=fun z:(ℂ × ℂ) × FiniteRawJet V=>(finiteRawJetMatrix z.2 j false).det) (x:=z) (((continuous_finiteRawJetMatrix j false).matrix_det.comp continuous_snd).continuousAt)
 exact ((continuous_snd.comp continuous_fst).continuousAt.prodMk ((continuous_fst.comp continuous_fst).continuousAt.mul he)).prodMk ((continuousAt_finiteJetExterior z.2 hu).comp (f:=Prod.snd) (x:=z) continuous_snd.continuousAt)
theorem weak (j:V)(μ:ℕ→Measure ((ℂ × ℂ) × FiniteRawJet V))[∀n,IsProbabilityMeasure (μ n)](ξ:Measure ((ℂ × ℂ) × FiniteRawJet V))[IsProbabilityMeasure ξ]
 (hw:WeakLawConverges μ ξ)(hu:∀ᵐ z ∂ξ,∀i,IsUnit (finiteRawJetMatrix z.2 i false)):
 WeakLawConverges (fun n=>(μ n).map (obs j)) (ξ.map (obs j)):=by
 let e:((ℂ × ℂ) × (V→RawValue)) ≃ₜ ((ℂ × ℂ) × ((V × RawRealCoordinate)→ℝ)):= (Homeomorph.refl (ℂ × ℂ)).prodCongr (rawFieldRealHomeomorph V)
 let f:=e ∘ obs j
 have hf:Measurable f:=e.continuous.measurable.comp (mobs j)
 have hm:=weakLaw_map_of_ae_continuous μ ξ hw f hf (hu.mono (fun x h=>e.continuous.continuousAt.comp (cobs j x h)))
 have hall:=weakLaw_map _ _ hm e.symm e.symm.continuous
 have he:e.symm ∘ f=obs j:=by funext x;exact e.symm_apply_apply (obs j x)
 simpa only [Measure.map_map e.symm.continuous.measurable hf,he] using hall
#print axioms weak
end Vu.DefectSignedExteriorTransform
