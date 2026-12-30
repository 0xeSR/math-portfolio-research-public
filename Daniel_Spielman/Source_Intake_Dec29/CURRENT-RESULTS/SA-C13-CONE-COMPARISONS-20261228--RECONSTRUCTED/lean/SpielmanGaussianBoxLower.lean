import SpielmanGaussianModel

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace SmoothedGaussian

/-- A uniform positive lower bound on the standard Gaussian density for
all x in [-2,2]. -/
noncomputable def gaussianBoxConstant : ℝ := gaussianPDFReal 0 1 2

theorem gaussianBoxConstant_pos : 0 < gaussianBoxConstant :=
  gaussianPDFReal_pos 0 1 2 (by norm_num)

lemma gaussianPDFReal_standard_ge_boxConstant {x : ℝ} (hx : |x| ≤ 2) :
    gaussianBoxConstant ≤ gaussianPDFReal 0 1 x := by
  have hx' := abs_le.mp hx
  have hx2 : x^2 ≤ 4 := by nlinarith [mul_nonneg (by linarith : 0≤2-x) (by linarith : 0≤2+x)]
  unfold gaussianBoxConstant gaussianPDFReal
  push_cast
  simp only [sub_zero, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

/-- The probability of a scalar closed interval of radius δ about any center
in [-1,1] is at least δ times the positive fixed density bound. -/
theorem gaussian_standard_interval_lower (center δ : ℝ)
    (hc : |center| ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (δ * gaussianBoxConstant) ≤
      gaussianReal 0 1 (Metric.closedBall center δ) := by
  have hbox (x : ℝ) (hx : x ∈ Metric.closedBall center δ) : |x| ≤ 2 := by
    have hdist : |x-center| ≤ δ := by simpa [Real.dist_eq] using (Metric.mem_closedBall.mp hx)
    calc
      |x| = |(x-center)+center| := by ring_nf
      _ ≤ |x-center| + |center| := abs_add_le _ _
      _ ≤ 2 := by linarith
  rw [gaussianReal_apply _ (by norm_num : (1:ℝ≥0)≠0)]
  calc
    ENNReal.ofReal (δ*gaussianBoxConstant)
        ≤ ENNReal.ofReal ((2*δ)*gaussianBoxConstant) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [gaussianBoxConstant_pos])
    _ = ∫⁻ x in Metric.closedBall center δ, ENNReal.ofReal gaussianBoxConstant := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_closedBall,
        ← ENNReal.ofReal_mul gaussianBoxConstant_pos.le]
      congr 1
      ring
    _ ≤ ∫⁻ x in Metric.closedBall center δ, gaussianPDF 0 1 x :=
      setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x hx =>
        ENNReal.ofReal_le_ofReal (gaussianPDFReal_standard_ge_boxConstant (hbox x hx))

/-- For any finite collection of independent standard Gaussian coordinates,
the probability of a product of intervals has the desired exponential lower
bound. This uses the actual product measure pushed into EuclideanSpace. -/
theorem isotropic_standard_box_lower {ι : Type*} [Fintype ι]
    (center : ι → ℝ) (δ : ℝ) (hc : ∀ a, |center a| ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ * gaussianBoxConstant) ^ Fintype.card ι ≤
      (isotropic (ι:=ι) 1).real {d | ∀ a, |d a-center a| ≤ δ} := by
  classical
  let S : ι → Set ℝ := fun a => Metric.closedBall (center a) δ
  have hS : MeasurableSet (Set.pi Set.univ S) :=
    MeasurableSet.pi Set.countable_univ (fun a _ => Metric.isClosed_closedBall.measurableSet)
  have hbox : {d : EuclideanSpace ℝ ι | ∀ a, |d a-center a| ≤ δ} =
      (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ⁻¹' Set.pi Set.univ S := by
    ext d
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,
      S,Metric.mem_closedBall,Real.dist_eq]
  have hmeas : MeasurableSet {d : EuclideanSpace ℝ ι | ∀ a, |d a-center a| ≤ δ} := by
    rw [hbox]
    exact (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable hS
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
      {d : EuclideanSpace ℝ ι | ∀ a, |d a-center a| ≤ δ} = Set.pi Set.univ S := by
    rw [hbox, ← Set.preimage_comp]
    rfl
  have hmeasure : isotropic (ι:=ι) 1 {d | ∀ a, |d a-center a| ≤ δ} =
      ∏ a : ι, gaussianReal 0 1 (S a) := by
    unfold isotropic
    have hf : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    rw [Measure.map_apply hf hmeas,hpre,Measure.pi_pi]
  have hpos : 0 ≤ δ * gaussianBoxConstant := mul_nonneg hδ.le gaussianBoxConstant_pos.le
  have hscalar (a : ι) : δ * gaussianBoxConstant ≤ (gaussianReal 0 1 (S a)).toReal := by
    have h := gaussian_standard_interval_lower (center a) δ (hc a) hδ hδ1
    have h' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).2 h
    simpa only [ENNReal.toReal_ofReal hpos] using h'
  rw [measureReal_def,hmeasure,ENNReal.toReal_prod]
  calc
    (δ * gaussianBoxConstant)^Fintype.card ι =
        ∏ a : ι, δ * gaussianBoxConstant := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hpos) (fun a _ => hscalar a)

/-- Square n×n specialization, with the exact exponent n². -/
theorem gaussian_matrix_box_lower (n : ℕ) (center : Fin n × Fin n → ℝ) (δ : ℝ)
    (hc : ∀ a, |center a| ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ * gaussianBoxConstant) ^ (n*n) ≤
      (isotropic (ι:=Fin n × Fin n) 1).real {d | ∀ a, |d a-center a|≤δ} := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    isotropic_standard_box_lower center δ hc hδ hδ1

#print axioms gaussianBoxConstant_pos
#print axioms gaussian_standard_interval_lower
#print axioms isotropic_standard_box_lower
#print axioms gaussian_matrix_box_lower

end SmoothedGaussian

