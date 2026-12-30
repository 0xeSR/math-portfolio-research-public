import SpielmanC13AngularFullRecovery
namespace C13Repair
open MeasureTheory Set SmoothedGaussian BiconicSmoothed Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
noncomputable section
variable {m n:ℕ}
set_option maxHeartbeats 1000000

/-- Literal whole (unscaled) cone-image condition, with the needed nonzero
feasible witness to distinguish it from the apex-inclusive source. -/
def nonzeroUnnormalizedEvent (K : Set (V m)) (C : ProperCone ℝ (V n)) (ε : ℝ) : Set (Mat m n) :=
  {A | (∃ x∈K,applyMat A x∈C ∧ applyMat A x≠0) ∧
    ∀ x∈K,applyMat A x∈C  → 
      ∃ z∈frontier (C:Set (V n)),dist (applyMat A x) z≤ε*angle C}

/-- A homogeneous cone's whole unscaled image condition implies the
normalized angular condition at *every* positive angular width. This
clarifies the quantifier difference; it does not fix the source apex. -/
theorem unnormalized_subset_angular (K : Set (V m)) (C : ProperCone ℝ (V n))
    (hK : ∀ x∈K,∀ r:ℝ,0≤r → r•x∈K)
    (ε δ : ℝ) (he : 0≤ε) (hd : 0<δ) (hΘ : 0≤angle C) :
    nonzeroUnnormalizedEvent K C ε ⊆ angularFrontierEvent K C δ := by
  intro A hA
  obtain ⟨⟨x,hx,hAx,hne⟩,hall⟩ := hA
  have hxne : x≠0 := by
    intro hx0; apply hne; rw [hx0,map_zero]
  have hxn : 0<‖x‖ := norm_pos_iff.mpr hxne
  have hy : ‖x‖⁻¹•x ∈ K := hK x hx _ (inv_nonneg.mpr hxn.le)
  have hnorm : ‖‖x‖⁻¹ • x‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hxne
  refine ⟨⟨‖x‖⁻¹•x,hy,hnorm,?_,?_⟩,?_⟩
  · rw [map_smul]; exact C.smul_mem hAx (inv_nonneg.mpr hxn.le)
  · rw [map_smul]
    exact smul_ne_zero (inv_ne_zero hxn.ne') hne
  intro y hy hyn hAy hyne
  let w := applyMat A y
  have hw : 0<‖w‖ := norm_pos_iff.mpr hyne
  let r := (ε+1)/δ
  have hr : 0<r := by dsimp [r]; positivity
  have hscalar : 0<r*‖w‖⁻¹ := mul_pos hr (inv_pos.mpr hw)
  have hky := hK y hy (r*‖w‖⁻¹) hscalar.le
  have hcy : applyMat A ((r*‖w‖⁻¹)•y)∈C := by
    rw [map_smul]; exact C.smul_mem hAy hscalar.le
  obtain ⟨z,hz,hnear⟩ := hall ((r*‖w‖⁻¹)•y) hky hcy
  have hz' := frontier_smul_pos C z hz r⁻¹ (inv_pos.mpr hr)
  refine ⟨r⁻¹•z,hz',?_⟩
  have hcalc : applyMat A ((r*‖w‖⁻¹)•y)=r•normalize w := by
    rw [map_smul]; unfold normalize; rw [smul_smul]
  rw [hcalc,dist_eq_norm] at hnear
  have hscale : normalize w-r⁻¹•z=r⁻¹•(r•normalize w-z) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  change dist (normalize w) (r⁻¹•z)≤δ*angle C
  rw [dist_eq_norm,hscale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have H := mul_le_mul_of_nonneg_left hnear (inv_nonneg.mpr hr.le)
  have hrbound : r⁻¹*ε≤δ := by
    rw [inv_mul_eq_div,div_le_iff₀ hr]
    dsimp [r]
    field_simp [hd.ne']
    <;> linarith
  exact H.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hrbound hΘ)

/-- Positive-angle, nonzero-witness whole-cone boundary event has zero
outer measure under the proved normalized angular bound. This is not the
apex-inclusive printed second event. -/
theorem unnormalized_nonzero_measure_zero (K : Set (V m)) (hK : IsClosed K)
    (C : ProperCone ℝ (V n)) (hcone : ∀ x∈K,∀ r:ℝ,0≤r → r•x∈K)
    (hm:0<m)(hn:0<n)(hΘ:0<angle C)(ε:ℝ)(he:0≤ε)
    (a:Mat m n)(ha:‖a‖≤1)(v:ℝ≥0)(hv:v≠0)(hv1:v≤1):
    isotropic v {g:Mat m n|a+g∈nonzeroUnnormalizedEvent K C ε}=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  change _ ≤ (0:ℝ≥0∞) + (η:ℝ≥0∞)
  rw [zero_add]
  let D : ℝ := 256*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)+(m:ℝ)*(n:ℝ)
  have hD : 0<D := by dsimp [D]; positivity
  have hηR : (0:ℝ)<η := by exact_mod_cast hη
  have hσ : 0<Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  let δ : ℝ := Real.sqrt (v:ℝ)*(((η:ℝ)/D)^2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hsub : {g:Mat m n|a+g∈nonzeroUnnormalizedEvent K C ε}⊆
      {g:Mat m n|a+g∈angularFrontierEvent K C δ} :=
    fun g hg=>unnormalized_subset_angular K C hcone ε δ he hδ hΘ.le hg
  apply (measure_mono hsub).trans
  apply (angular_frontier_gaussian K hK C hm hn hΘ δ hδ a ha v hv hv1).trans
  have heq : D*Real.sqrt (δ/Real.sqrt (v:ℝ))=(η:ℝ) := by
    have hdiv : δ/Real.sqrt (v:ℝ)=((η:ℝ)/D)^2 := by unfold δ; field_simp
    rw [hdiv,Real.sqrt_sq (by positivity)]
    field_simp
  change ENNReal.ofReal (D*Real.sqrt (δ/Real.sqrt (v:ℝ)))≤_
  rw [heq,ENNReal.ofReal_coe_nnreal]

#print axioms unnormalized_subset_angular
#print axioms unnormalized_nonzero_measure_zero
end
end C13Repair
