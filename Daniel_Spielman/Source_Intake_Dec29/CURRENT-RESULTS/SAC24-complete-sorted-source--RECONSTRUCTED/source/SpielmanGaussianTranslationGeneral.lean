import SpielmanCenteredGaussianTranslationDensity
open MeasureTheory ProbabilityTheory Set Filter Finset SmoothedGaussian
open scoped NNReal ENNReal RealInnerProductSpace
namespace FeasibilitySmoothed
variable {ι : Type*} [Fintype ι]

noncomputable def tilt (v : ℝ≥0) (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((a*x-a^2/2)/(v:ℝ)))

lemma scalar_translation (v : ℝ≥0) (hv : v≠0) (a : ℝ) :
    gaussianReal a v=(gaussianReal 0 v).withDensity (tilt v a) := by
  rw [gaussianReal_of_var_ne_zero _ hv,gaussianReal_of_var_ne_zero _ hv]
  rw [←withDensity_mul _ (by fun_prop) (by unfold tilt;fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply,gaussianPDF,gaussianPDFReal,tilt,sub_zero]
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [mul_assoc (Real.sqrt _)⁻¹ (Real.exp _) (Real.exp _),←Real.exp_add]
  congr 1
  apply congrArg Real.exp
  have hv' : (v:ℝ)≠0 := by exact_mod_cast hv
  field_simp [hv']
  ring_nf <;> norm_num <;> (first | rfl | exact Or.inl rfl)

theorem product_translation (v : ℝ≥0) (hv : v≠0) (a : ι→ℝ) :
    Measure.map (fun x : ι→ℝ=>fun i=>x i+a i)
        (Measure.pi (fun _ : ι=>gaussianReal 0 v)) =
      (Measure.pi (fun _ : ι=>gaussianReal 0 v)).withDensity
        (fun x=>ENNReal.ofReal (Real.exp ((∑ i : ι,(a i*x i-(a i)^2/2))/(v:ℝ)))) := by
  have hm (i : ι) : (gaussianReal 0 v).map (fun x : ℝ=>x+a i)=gaussianReal (a i) v := by
    simp [gaussianReal_map_add_const]
  haveI (i : ι) : SigmaFinite ((gaussianReal 0 v).map (fun x : ℝ=>x+a i)) := by rw [hm]; infer_instance
  rw [show Measure.map (fun x : ι→ℝ=>fun i=>x i+a i) (Measure.pi (fun _ : ι=>gaussianReal 0 v))=
    Measure.pi (fun i=>(gaussianReal 0 v).map (fun x : ℝ=>x+a i)) from
      Measure.pi_map_pi (μ:=fun _=>gaussianReal 0 v) (f:=fun i (x:ℝ)=>x+a i) (fun _=>by fun_prop)]
  simp_rw [hm]
  rw [CenteredGaussianSVD.pi_density (fun _=>gaussianReal 0 v) (fun i=>gaussianReal (a i) v) (fun i=>tilt v (a i))
    (fun _=>by unfold tilt;fun_prop) (fun i=>scalar_translation v hv (a i))]
  congr 1
  funext x
  rw [Finset.sum_div,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _)]
  rfl

/-- An exact RN formula for translated Gaussian vectors of arbitrary dimension and variance. -/
theorem translated_expectation (v : ℝ≥0) (hv : v≠0) (a : E ι) (F : E ι→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g : E ι,F (g+a) ∂isotropic v)=
      ∫⁻ g : E ι,ENNReal.ofReal (Real.exp ((⟪a,g⟫-‖a‖^2/2)/(v:ℝ)))*F g ∂isotropic v := by
  let G : (ι→ℝ)→ℝ≥0∞ := fun x=>F (WithLp.toLp 2 x)
  have hm : Measurable (WithLp.toLp 2 : (ι→ℝ)→E ι) := (MeasurableEquiv.toLp 2 _).measurable
  have hG : Measurable G := hF.comp hm
  have htilt : Measurable (fun g : E ι=>ENNReal.ofReal (Real.exp ((⟪a,g⟫-‖a‖^2/2)/(v:ℝ)))) := by fun_prop
  unfold isotropic
  rw [lintegral_map (f:=fun g : E ι=>F (g+a)) (hF.comp (measurable_id.add measurable_const)) hm,lintegral_map (f:=fun g : E ι=>ENNReal.ofReal (Real.exp ((⟪a,g⟫-‖a‖^2/2)/(v:ℝ)))*F g) (htilt.mul hF) hm]
  change (∫⁻ x : ι→ℝ,G (fun i=>x i+a i) ∂Measure.pi (fun _ : ι=>gaussianReal 0 v))=_
  rw [←lintegral_map hG (by fun_prop : Measurable (fun x : ι→ℝ=>fun i=>x i+a i)),product_translation v hv a.ofLp,
    lintegral_withDensity_eq_lintegral_mul]
  · apply lintegral_congr
    intro x
    simp only [Pi.mul_apply,G]
    congr 1
    simp only [PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq]
    change ENNReal.ofReal (Real.exp ((∑ i,(a i*x i-(a i)^2/2))/(v:ℝ)))=
      ENNReal.ofReal (Real.exp (((∑ i,x i*a i)-(∑ i,(a i)^2)/2)/(v:ℝ)))
    congr 3
    rw [Finset.sum_sub_distrib,Finset.sum_div]
    simp [mul_comm]
  · fun_prop
  · exact hG

/-- Gaussian mass under a translation of a bounded measurable set cannot
decrease by more than the explicit exponential density ratio. -/
theorem translate_bounded_lower (v : ℝ≥0) (hv : v≠0) (B : Set (E ι)) (hB : MeasurableSet B)
    (u : E ι) (R D : ℝ) (hR : 0≤R) (hD : ‖u‖≤D)
    (hbound : ∀ x∈B,‖x‖≤R) :
    ENNReal.ofReal (Real.exp (-(D*R+D^2/2)/(v:ℝ)))*isotropic v B ≤
      isotropic v {g : E ι | g-u∈B} := by
  have hm : MeasurableSet {g : E ι | g-u∈B} := (measurable_id.sub measurable_const) hB
  rw [←lintegral_indicator_one hm,←lintegral_indicator_one hB]
  change _ * (∫⁻ g : E ι,B.indicator (fun _=>1) g ∂isotropic v)≤
    ∫⁻ g : E ι,B.indicator (fun _=>1) (g+(-u)) ∂isotropic v
  rw [translated_expectation v hv (-u) _ (measurable_const.indicator hB),
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro g
  dsimp only
  by_cases hg : g∈B
  · rw [indicator_of_mem hg, mul_one,mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hC := abs_real_inner_le_norm (-u) g
    have hgn := hbound g hg
    rw [norm_neg] at hC
    have hi : -(D*R)≤⟪-u,g⟫ := by
      have hh := mul_le_mul hD hgn (norm_nonneg _) ((norm_nonneg _).trans hD)
      have h' := (abs_le.mp (hC.trans hh)).1
      exact h'
    have hs : ‖-u‖^2≤D^2 := by rw [norm_neg]; exact pow_le_pow_left₀ (norm_nonneg u) hD 2
    apply div_le_div_of_nonneg_right _ v.coe_nonneg
    linarith
  · simp [hg]

#print axioms translate_bounded_lower
end FeasibilitySmoothed
