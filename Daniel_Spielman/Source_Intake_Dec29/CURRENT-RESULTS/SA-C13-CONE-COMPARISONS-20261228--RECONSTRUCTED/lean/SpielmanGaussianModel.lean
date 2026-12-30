import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Complex
namespace SmoothedGaussian
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
noncomputable def isotropic (v : ℝ≥0) : Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (WithLp.toLp 2)
instance (v : ℝ≥0) : IsProbabilityMeasure (isotropic (ι:=ι) v) := by
  unfold isotropic
  apply Measure.isProbabilityMeasure_map
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable

theorem char_isotropic (v : ℝ≥0) (t : EuclideanSpace ℝ ι) :
    charFun (isotropic v) t =
      Complex.exp (-(v:ℂ)*(‖t‖:ℂ)^2/2) := by
  unfold isotropic
  rw [charFun_pi]
  simp_rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  have h : (‖t‖:ℂ)^2 = ∑ i, (t i:ℂ)^2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq t
  rw [h]
  simp_rw [div_eq_mul_inv, neg_mul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

lemma char_map_isometry (μ : Measure (EuclideanSpace ℝ ι))
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ κ) :
    charFun (μ.map U) t = charFun μ (U.symm t) := by
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [U.inner_map_eq_flip]

theorem isotropic_map_isometry (v : ℝ≥0)
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    (isotropic (ι:=ι) v).map U = isotropic (ι:=κ) v := by
  haveI : IsProbabilityMeasure ((isotropic (ι:=ι) v).map U) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  rw [char_map_isometry,char_isotropic,char_isotropic,U.symm.norm_map]

#print axioms char_isotropic
#print axioms isotropic_map_isometry

variable (ι) in
abbrev E := EuclideanSpace ℝ ι

noncomputable def normalCoord (w : E ι) (x : E ι) : ℝ := @inner ℝ _ _ x w
noncomputable def residual (w : E ι) (x : E ι) : E ι := x - normalCoord w x • w

lemma normal_measurable (w : E ι) : Measurable (normalCoord w) := by
  unfold normalCoord
  fun_prop

lemma residual_measurable (w : E ι) : Measurable (residual w) := by
  unfold residual normalCoord
  fun_prop

lemma char_coord (v : ℝ≥0) (w : E ι) (t : ℝ) :
    charFun ((isotropic v).map (normalCoord w)) t = charFun (isotropic v) (t • w) := by
  rw [charFun_apply, integral_map (normal_measurable w).aemeasurable (by fun_prop), charFun_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  have h : @inner ℝ ℝ _ (normalCoord w x) t = t * normalCoord w x := by rfl
  rw [h,real_inner_smul_right]
  simp [normalCoord]

theorem normal_coord_gaussian (v : ℝ≥0) (w : E ι) (hw : ‖w‖=1) :
    (isotropic v).map (normalCoord w) = gaussianReal 0 v := by
  haveI : IsProbabilityMeasure ((isotropic v).map (normalCoord w)) :=
    Measure.isProbabilityMeasure_map (normal_measurable w).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [char_coord,char_isotropic,charFun_gaussianReal,norm_smul,hw,mul_one,Real.norm_eq_abs]
  have hh : ((|t|:ℝ):ℂ)^2 = (t:ℂ)^2 := by exact_mod_cast sq_abs t
  rw [hh]
  simp
  congr 1 <;> ring

lemma residual_self_adjoint (w x y : E ι) :
    @inner ℝ _ _ (residual w x) y = @inner ℝ _ _ x (residual w y) := by
  simp only [residual,normalCoord,inner_sub_left,inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm y w]
  ring

lemma residual_orthogonal (w y : E ι) (hw : ‖w‖=1) : @inner ℝ _ _ w (residual w y) = 0 := by
  have hww : @inner ℝ _ _ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  simp [residual,normalCoord,inner_sub_right,real_inner_smul_right,hw,real_inner_comm w y]

lemma char_residual (v : ℝ≥0) (w t : E ι) :
    charFun ((isotropic v).map (residual w)) t =
      charFun (isotropic v) (residual w t) := by
  rw [charFun_apply,integral_map (residual_measurable w).aemeasurable (by fun_prop),charFun_apply]
  simp only [residual_self_adjoint]

#print axioms normal_coord_gaussian
#print axioms residual_orthogonal
#print axioms char_residual
theorem gaussian_coord_residual_product (v : ℝ≥0) (w : E ι) (hw : ‖w‖=1) :
    (isotropic v).map (fun x => (normalCoord w x, residual w x)) =
      (gaussianReal 0 v).prod ((isotropic v).map (residual w)) := by
  let μ := isotropic (ι:=ι) v
  let f : E ι → ℝ × E ι := fun x => (normalCoord w x, residual w x)
  have hf : Measurable f := (normal_measurable w).prodMk (residual_measurable w)
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (μ.map (residual w)) :=
    Measure.isProbabilityMeasure_map (residual_measurable w).aemeasurable
  change μ.map f = (gaussianReal 0 v).prod (μ.map (residual w))
  apply (charFun_eq_prod_iff).mp
  intro t
  let a := (WithLp.ofLp t).1
  let b := (WithLp.ofLp t).2
  have hleft : charFun ((μ.map f).map (WithLp.toLp 2)) t =
      charFun μ (a • w + residual w b) := by
    have hg : Measurable (WithLp.toLp 2 : ℝ × E ι → WithLp 2 (ℝ × E ι)) :=
      (MeasurableEquiv.toLp 2 (ℝ × E ι)).measurable
    rw [Measure.map_map hg hf]
    rw [charFun_apply,integral_map (hg.comp hf).aemeasurable (by fun_prop),
      charFun_apply]
    apply integral_congr_ae
    filter_upwards [] with x
    have hinner : @inner ℝ (WithLp 2 (ℝ × E ι)) _ (WithLp.toLp 2 (f x)) t =
        @inner ℝ _ _ x (a • w + residual w b) := by
      rw [WithLp.prod_inner_apply]
      change @inner ℝ ℝ _ (normalCoord w x) a + @inner ℝ _ _ (residual w x) b = _
      rw [residual_self_adjoint,inner_add_right,real_inner_smul_right]
      rfl
    simp only [Function.comp_apply,hinner]
  rw [hleft]
  change charFun (isotropic v) (a • w + residual w b) =
    charFun (gaussianReal 0 v) a * charFun ((isotropic v).map (residual w)) b
  rw [← normal_coord_gaussian v w hw, char_coord,char_residual,
    char_isotropic,char_isotropic,char_isotropic,← Complex.exp_add]
  congr 1
  have hortho : @inner ℝ _ _ (a • w) (residual w b) = 0 := by
    rw [real_inner_smul_left,residual_orthogonal w b hw,mul_zero]
  have hn : ‖a • w + residual w b‖^2 =
      ‖a • w‖^2 + ‖residual w b‖^2 := by
    simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr hortho
  have hnc : (‖a • w + residual w b‖:ℂ)^2 =
      (‖a • w‖:ℂ)^2 + (‖residual w b‖:ℂ)^2 := by exact_mod_cast hn
  rw [hnc]
  ring

#print axioms gaussian_coord_residual_product

theorem coord_gaussian_general (v : ℝ≥0) (w : E ι) :
    (isotropic v).map (normalCoord w) =
      gaussianReal 0 (v * ⟨‖w‖^2, by positivity⟩) := by
  haveI : IsProbabilityMeasure ((isotropic v).map (normalCoord w)) :=
    Measure.isProbabilityMeasure_map (normal_measurable w).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [char_coord,char_isotropic,charFun_gaussianReal,norm_smul,Real.norm_eq_abs]
  have hh : ((|t|:ℝ):ℂ)^2 = (t:ℂ)^2 := by exact_mod_cast sq_abs t
  simp only [Complex.ofReal_mul, mul_pow,hh,NNReal.coe_mul,NNReal.coe_mk,Complex.ofReal_zero,
    mul_zero,zero_mul,zero_sub]
  congr 1
  push_cast
  ring

theorem coord_mgf (w : E ι) (hw : ‖w‖≤1) (t : ℝ) :
    Integrable (fun x : E ι => Real.exp (t * normalCoord w x)) (isotropic 1) ∧
    (∫ x, Real.exp (t*normalCoord w x) ∂isotropic 1) ≤ Real.exp (t^2/2) := by
  have hmap := coord_gaussian_general (1:ℝ≥0) w
  have hmgf := mgf_gaussianReal hmap t
  have hpos : 0 < mgf (normalCoord w) (isotropic 1) t := by rw [hmgf]; positivity
  refine ⟨(mgf_pos_iff.mp hpos), ?_⟩
  change mgf (normalCoord w) (isotropic 1) t ≤ _
  rw [hmgf]
  simp only [mul_zero,zero_add,one_mul,NNReal.coe_mk,Real.exp_le_exp]
  have hn : ‖w‖^2≤1 := by nlinarith [norm_nonneg w]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg t)]

#print axioms coord_gaussian_general
#print axioms coord_mgf

end SmoothedGaussian
