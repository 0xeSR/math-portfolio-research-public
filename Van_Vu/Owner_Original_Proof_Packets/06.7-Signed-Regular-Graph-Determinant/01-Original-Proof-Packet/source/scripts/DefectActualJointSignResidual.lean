import scripts.DefectActualCompactFixedHeightGate
import scripts.DefectActualSignedEndpoint
/-! The original model, with no extra magnitude condition. The last signed conclusion
still explicitly requires cancellation of the genuine signed Fourier transform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectActualSignedEndpoint
open Vu.DefectSignedCharacteristicSplit Vu.DefectSignedConditionalLaw
namespace Vu.DefectActualJointSignResidual
theorem magnitude (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]:
 Tendsto (fun n=>realLaw (N n) d) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
 Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|detReal g=0}) atTop (𝓝 0):=by
 obtain ⟨m,hm,rfl⟩:∃m:ℕ,0 < m ∧ d=m+2:=⟨d-2,by omega,by omega⟩
 exact Vu.DefectActualCompactFixedHeightGate.magnitude hm N hn hi
theorem signed (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (hs:∀u:ℝ,Tendsto (fun n=>∫ g,(signMark (detReal g):ℂ)*phase u (realNormalized (N n) d g)
       ∂regularGraphLaw (N n) d) atTop (𝓝 0)):
    Tendsto (fun n=>(regularGraphLaw (N n) d).real (positive (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n=>(regularGraphLaw (N n) d).real (negative (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (positive (N n) d)
      (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
    Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (negative (N n) d)
      (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) :=by
 obtain ⟨h,hz⟩:=magnitude N d hd hn hi
 apply actual_signed_endpoint N d _ hs hz
 intro u
 have hw:=Vu.DefectLevyBridge.charFun_tendsto_weak h u
 simpa only [realLaw,char_graphLawMap,Vu.DefectLevyBridge.standardNormal_char] using hw
#print axioms magnitude
#print axioms signed
end Vu.DefectActualJointSignResidual
