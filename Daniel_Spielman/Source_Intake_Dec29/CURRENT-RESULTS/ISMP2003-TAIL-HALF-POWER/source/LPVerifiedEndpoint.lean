import LPSourceBorel
import LPSourceStatus
namespace LPLine
open Set MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 500000
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

theorem spectral_cont : Continuous (spectral (I:=I) (J:=J)) := by
  let L : AMat I J ≃ₗ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J) :=
    (Matrix.toEuclideanLin (m:=J) (n:=I) (𝕜:=ℝ)).trans LinearMap.toContinuousLinearMap
  exact continuous_norm.comp L.toLinearMap.continuous_of_finiteDimensional

theorem normalizedCut_cont (ε:ℝ) :
    Continuous (fun p:Data I J×(V I×V J)=>ENNReal.ofReal (ε/sourceFactor p.1 p.2.1 p.2.2)) := by
  apply ENNReal.continuous_ofReal.comp
  apply continuous_const.div
  · have hspec := spectral_cont.comp (show Continuous (fun p:Data I J×(V I×V J)=>p.1.1) by fun_prop)
    have hx : Continuous (fun p:Data I J×(V I×V J)=> ‖WithLp.toLp 2 p.2.1‖) :=
      continuous_norm.comp ((PiLp.continuous_toLp _ _).comp (continuous_fst.comp continuous_snd))
    have hy : Continuous (fun p:Data I J×(V I×V J)=> ‖WithLp.toLp 2 p.2.2‖) :=
      continuous_norm.comp ((PiLp.continuous_toLp _ _).comp (continuous_snd.comp continuous_snd))
    exact ((hspec.add continuous_const).pow 7).mul (((continuous_const.add hx).add hy).pow 4)
  · intro p
    have hs : 0≤spectral p.1.1 := norm_nonneg _
    unfold sourceFactor
    positivity

/-- Pull a compact-witness projection back along a measurable threshold graph. -/
theorem witness_weight_measurable {D W:Type*} [TopologicalSpace D] [MeasurableSpace D]
    [BorelSpace D] [SecondCountableTopology D] [MetricSpace W] [ProperSpace W] [Inhabited W]
    (G:Set (D×W)) (hG:IsClosed G) (f:D→ℝ≥0∞) (hf:Measurable f)
    (g:D×W→ℝ≥0∞) (hg:Continuous g) :
    MeasurableSet {d | ∃ w:W,(d,w)∈G ∧ f d≤g (d,w)} := by
  let K : ((D×ℝ≥0∞)×W) → D×W := fun p=>(p.1.1,p.2)
  have hK : Continuous K := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  let S : Set ((D×ℝ≥0∞)×W) := (K ⁻¹' G) ∩ {p | p.1.2≤g (K p)}
  have hm : IsClosed S := (hG.preimage hK).inter
    (isClosed_le (show Continuous (fun p:(D×ℝ≥0∞)×W=>p.1.2) from continuous_snd.comp continuous_fst) (hg.comp hK))
  have hproj := exists_closed_measurable (D:=D×ℝ≥0∞) (X:=W) S hm
  have hgraph : Measurable (fun d:D=>(d,f d)) := measurable_id.prodMk hf
  exact hgraph hproj

attribute [local irreducible] sourceDelta sourceFactor cert in
theorem sourceEvent_measurable (ε:ℝ) : MeasurableSet (sourceEvent (I:=I) (J:=J) ε) := by
  have h := witness_weight_measurable (D:=Data I J) (W:=V I×V J)
    {p | cert p.1 p.2.1 p.2.2} (cert_closed (I:=I) (J:=J)) sourceDelta sourceDelta_measurable
    (fun p=>ENNReal.ofReal (ε/sourceFactor p.1 p.2.1 p.2.2)) (normalizedCut_cont ε)
  simpa only [sourceEvent,Prod.exists,Set.mem_setOf_eq] using h

/-- Closed endpoint: actual boundedness, infinite threshold on the other statuses,
Borel measurability, and the unconditional Gaussian small-gap tail. -/
theorem verified_gaussian_source (v:ℝ≥0) (hv:v≠0) (A₀:AMat I J) (b₀:V J) (c₀:V I)
    {ε:ℝ} (hε:0<ε) :
    (∀ d:Data I J,feasibleBounded d ↔ ∃ x y,cert d x y) ∧
    (∀ d:Data I J,¬feasibleBounded d → sourceDelta d=⊤) ∧
    MeasurableSet (sourceEvent (I:=I) (J:=J) ε) ∧
    independentLaw (gaussianMatrix v A₀) v b₀ c₀ (sourceEvent ε) ≤
    (Fintype.card (Index I J):ℝ≥0∞) * densityCap v * ENNReal.ofReal (10*Real.sqrt 2*dimFactor I J) * ENNReal.ofReal (Real.sqrt ε) :=
  ⟨bounded_iff_cert,fun _=>delta_infinite_outside_source_status,sourceEvent_measurable ε,gaussian_source_half_power v hv A₀ b₀ c₀ hε⟩

#print axioms sourceEvent_measurable
#print axioms verified_gaussian_source
end
end LPLine
