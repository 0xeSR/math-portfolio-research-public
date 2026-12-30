import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Vu.DefectSignedCharacteristicSplit
variable {Ω : Type*} [MeasurableSpace Ω]

def phase (u x:ℝ) : ℂ := Complex.exp (((u*x:ℝ):ℂ)*Complex.I)
def signMark (x : ℝ) : ℝ := if 0<x then 1 else if x<0 then -1 else 0

theorem phase_norm (u x:ℝ) : ‖phase u x‖=1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem pointwise_split (d x u : ℝ) :
    (if 0<d then phase u x else 0) =
      (phase u x+(signMark d:ℂ)*phase u x-(if d=0 then phase u x else 0))/2 ∧
    (if d<0 then phase u x else 0) =
      (phase u x-(signMark d:ℂ)*phase u x-(if d=0 then phase u x else 0))/2 := by
  rcases lt_trichotomy d 0 with hn|h0|hp
  · simp [signMark,hn,not_lt.mpr hn.le,hn.ne]
  · subst d
    simp [signMark]
  · simp [signMark,hp,not_lt.mpr hp.le,hp.ne']

/-- Actual positive and negative subprobability characteristic functions
are exactly the half sum/difference of the usual and signed characteristic
functions, with an explicit singular-event correction. -/
theorem integral_split (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D X : Ω→ℝ) (hD : Measurable D) (hX : Measurable X) (u : ℝ) :
    let p := fun ω=>phase u (X ω)
    let s := fun ω=>(signMark (D ω):ℂ)*p ω
    let z := fun ω=>if D ω=0 then p ω else 0
    (∫ ω, (if 0<D ω then p ω else 0) ∂μ) =
      ((∫ ω,p ω ∂μ)+(∫ ω,s ω ∂μ)-(∫ ω,z ω ∂μ))/2 ∧
    (∫ ω, (if D ω<0 then p ω else 0) ∂μ) =
      ((∫ ω,p ω ∂μ)-(∫ ω,s ω ∂μ)-(∫ ω,z ω ∂μ))/2 := by
  dsimp only
  have hp : Integrable (fun ω=>phase u (X ω)) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact ((by unfold phase; fun_prop : Continuous (phase u)).measurable.comp hX).aestronglyMeasurable
    · filter_upwards [] with ω
      rw [phase_norm]
  have hsM : Measurable (fun ω=>signMark (D ω)) := by
    unfold signMark
    exact Measurable.ite (measurableSet_lt measurable_const hD) measurable_const
      (Measurable.ite (measurableSet_lt hD measurable_const) measurable_const measurable_const)
  have hsign : ∀ d : ℝ, |signMark d|≤1 := by
    intro d
    unfold signMark
    split_ifs <;> norm_num
  have hsi : Integrable (fun ω=>(signMark (D ω):ℂ)*phase u (X ω)) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact (Complex.continuous_ofReal.measurable.comp hsM).aestronglyMeasurable.mul hp.aestronglyMeasurable
    · filter_upwards [] with ω
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hsign _
  have hzM : MeasurableSet {ω|D ω=0} := measurableSet_eq_fun hD measurable_const
  have hzi : Integrable (fun ω=>if D ω=0 then phase u (X ω) else 0) μ := by
    simpa [Set.indicator] using hp.indicator hzM
  have hpa : Integrable (fun ω=>phase u (X ω)+(signMark (D ω):ℂ)*phase u (X ω)) μ := hp.add hsi
  have hps : Integrable (fun ω=>phase u (X ω)-(signMark (D ω):ℂ)*phase u (X ω)) μ := hp.sub hsi
  constructor
  · simp_rw [(pointwise_split _ _ _).1]
    rw [integral_div,integral_sub hpa hzi,integral_add hp hsi]
  · simp_rw [(pointwise_split _ _ _).2]
    rw [integral_div,integral_sub hps hzi,integral_sub hp hsi]

theorem singular_char_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D X : Ω→ℝ) (hD : Measurable D) (u : ℝ) :
    ‖∫ ω,(if D ω=0 then phase u (X ω) else 0) ∂μ‖≤μ.real {ω|D ω=0} := by
  calc
    _ ≤ ∫ ω,‖if D ω=0 then phase u (X ω) else 0‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by
      have he : (fun ω=>‖if D ω=0 then phase u (X ω) else 0‖) =
          ({ω|D ω=0}:Set Ω).indicator (fun _=>(1:ℝ)) := by
        funext ω
        simp only [Set.indicator,Set.mem_setOf_eq]
        by_cases h : D ω=0 <;> simp [h,phase_norm]
      rw [he,integral_indicator_const _ (measurableSet_eq_fun hD measurable_const)]
      simp
/-- Asymptotic joint signed characteristic endpoint, once the actual
signed weighted expectation is proved to vanish. -/
theorem signed_subchar_limit
    (P : ℕ→Measure Ω) [∀ n,IsProbabilityMeasure (P n)]
    (D X : ℕ→Ω→ℝ) (hD : ∀ n,Measurable (D n)) (hX : ∀ n,Measurable (X n)) (u : ℝ)
    (L : ℂ)
    (hu : Tendsto (fun n=>∫ ω,phase u (X n ω) ∂P n) atTop (𝓝 L))
    (hs : Tendsto (fun n=>∫ ω,(signMark (D n ω):ℂ)*phase u (X n ω) ∂P n) atTop (𝓝 0))
    (hz : Tendsto (fun n=>(P n).real {ω|D n ω=0}) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,(if 0<D n ω then phase u (X n ω) else 0) ∂P n) atTop (𝓝 (L/2)) ∧
    Tendsto (fun n=>∫ ω,(if D n ω<0 then phase u (X n ω) else 0) ∂P n) atTop (𝓝 (L/2)) := by
  have hsing : Tendsto (fun n=>∫ ω,(if D n ω=0 then phase u (X n ω) else 0) ∂P n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>singular_char_bound (P n) (D n) (X n) (hD n) u) hz
  constructor
  · simp_rw [(integral_split (P _) (D _) (X _) (hD _) (hX _) u).1]
    simpa using ((hu.add hs).sub hsing).div_const (2:ℂ)
  · simp_rw [(integral_split (P _) (D _) (X _) (hD _) (hX _) u).2]
    simpa using ((hu.sub hs).sub hsing).div_const (2:ℂ)

theorem signed_subchar_limit_varying
    (A : ℕ→Type*) [∀ n,MeasurableSpace (A n)]
    (P : ∀ n,Measure (A n)) [∀ n,IsProbabilityMeasure (P n)]
    (D X : ∀ n,A n→ℝ) (hD : ∀ n,Measurable (D n)) (hX : ∀ n,Measurable (X n)) (u : ℝ)
    (L : ℂ)
    (hu : Tendsto (fun n=>∫ ω,phase u (X n ω) ∂P n) atTop (𝓝 L))
    (hs : Tendsto (fun n=>∫ ω,(signMark (D n ω):ℂ)*phase u (X n ω) ∂P n) atTop (𝓝 0))
    (hz : Tendsto (fun n=>(P n).real {ω|D n ω=0}) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,(if 0<D n ω then phase u (X n ω) else 0) ∂P n) atTop (𝓝 (L/2)) ∧
    Tendsto (fun n=>∫ ω,(if D n ω<0 then phase u (X n ω) else 0) ∂P n) atTop (𝓝 (L/2)) := by
  have hsing : Tendsto (fun n=>∫ ω,(if D n ω=0 then phase u (X n ω) else 0) ∂P n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>singular_char_bound (P n) (D n) (X n) (hD n) u) hz
  constructor
  · simp_rw [(integral_split (P _) (D _) (X _) (hD _) (hX _) u).1]
    simpa using ((hu.add hs).sub hsing).div_const (2:ℂ)
  · simp_rw [(integral_split (P _) (D _) (X _) (hD _) (hX _) u).2]
    simpa using ((hu.sub hs).sub hsing).div_const (2:ℂ)

#print axioms signed_subchar_limit_varying
#print axioms signed_subchar_limit
#print axioms pointwise_split
#print axioms integral_split
#print axioms singular_char_bound
end Vu.DefectSignedCharacteristicSplit
