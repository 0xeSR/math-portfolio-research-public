import SpielmanBiconicFeasibility
import Mathlib.Analysis.Real.Pi.Bounds
import SpielmanGaussianTubeFubini
import SpielmanBiconicGaussianNorm
namespace C13Repair
open MeasureTheory ProbabilityTheory Set SmoothedGaussian BiconicSmoothed
open scoped RealInnerProductSpace ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {n:ℕ}

lemma norm_lintegral_bound :
    (∫⁻g:V n,ENNReal.ofReal ‖g‖ ∂isotropic 1)≤ENNReal.ofReal ((n:ℝ)+1):=by
  calc
    _≤∫⁻g:V n,ENNReal.ofReal (1+‖g‖^2) ∂isotropic 1:=lintegral_mono fun g=>ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖g‖-1)])
    _=ENNReal.ofReal ((n:ℝ)+1):=by
      simp_rw [ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (sq_nonneg _),ENNReal.ofReal_one]
      rw [lintegral_add_left measurable_const,frobenius_second_moment]
      simp [←ENNReal.ofReal_natCast,add_comm]
      rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by positivity : (0:ℝ)≤n) (by norm_num : (0:ℝ)≤1)]

lemma residual_norm_bound (w:V n) (hw:‖w‖=1) (g:V n):‖SmoothedGaussian.residual w g‖≤2*‖g‖:=by
  unfold SmoothedGaussian.residual
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,hw,mul_one]
  have h:=abs_real_inner_le_norm g w
  unfold normalCoord
  rw [hw,mul_one] at h
  linarith

lemma residual_norm_lintegral (w:V n) (hw:‖w‖=1):
    (∫⁻b:V n,ENNReal.ofReal ‖b‖ ∂(isotropic 1).map (SmoothedGaussian.residual w))≤ENNReal.ofReal (2*((n:ℝ)+1)):=by
  rw [lintegral_map (by fun_prop) (residual_measurable w)]
  calc
    _≤∫⁻g:V n,ENNReal.ofReal (2*‖g‖) ∂isotropic 1:=lintegral_mono fun g=>ENNReal.ofReal_le_ofReal (residual_norm_bound w hw g)
    _≤_:=by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul_left' norm_lintegral_bound _

lemma normalizerInv_le_one : (Real.sqrt (2*Real.pi))⁻¹≤1:=by
  have h : (1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
  have hh : (1:ℝ)≤Real.sqrt (2*Real.pi):=by simpa using Real.sqrt_le_sqrt h
  exact inv_le_one_iff₀.mpr (Or.inr hh)

/-- Small angular slab for a standard Gaussian, without invoking sphere/radial
independence. The independent normal/SmoothedGaussian.residual product suffices. -/
theorem angular_band (w:V n)(hw:‖w‖=1)(r:ℝ)(hr:0≤r)(hr1:r≤1/2):
    isotropic 1 {g:V n|0≤normalCoord w g ∧ normalCoord w g≤r*‖g‖}≤
      ENNReal.ofReal (4*r*((n:ℝ)+1)):=by
  let μ:=isotropic (ι:=Fin n) 1
  let ν:=μ.map (SmoothedGaussian.residual w)
  let f:V n→ℝ×V n:=fun g=>(normalCoord w g,SmoothedGaussian.residual w g)
  let T:Set (ℝ×V n):={p|0≤p.1 ∧ p.1≤2*r*‖p.2‖}
  have hf:Measurable f:=(normal_measurable w).prodMk (residual_measurable w)
  have hT:MeasurableSet T:=(measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (by fun_prop))
  have hsub : {g:V n|0≤normalCoord w g ∧ normalCoord w g≤r*‖g‖}⊆f⁻¹'T:=by
    intro g hg
    have hu : ‖g‖≤‖SmoothedGaussian.residual w g‖+normalCoord w g:=by
      calc
        _=‖SmoothedGaussian.residual w g+normalCoord w g•w‖:=by unfold SmoothedGaussian.residual; rw [sub_add_cancel]
        _≤_:=by apply (norm_add_le _ _).trans_eq; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg.1,hw,mul_one]
    have hm:=mul_le_mul_of_nonneg_left hu hr
    have hn:=mul_nonneg (show 0≤1/2-r by linarith) hg.1
    exact ⟨hg.1,by nlinarith only [hg.2,hm,hn]⟩
  apply (measure_mono hsub).trans
  rw [←Measure.map_apply hf hT]
  change μ.map f T≤_
  rw [show μ.map f=(gaussianReal 0 1).prod ν from gaussian_coord_residual_product 1 w hw,Measure.prod_apply_symm hT]
  calc
    _≤∫⁻b:V n,ENNReal.ofReal (2*r*‖b‖) ∂ν:=by
      apply lintegral_mono
      intro b
      change gaussianReal 0 1 (Icc 0 (2*r*‖b‖))≤_
      have hb:=SmoothedCondition.gaussian_interval_bound 0 (by norm_num : (1:ℝ≥0)≠0) 0 (2*r*‖b‖)
      simp only [NNReal.coe_one,mul_one,sub_zero] at hb
      exact hb.trans (by exact mul_le_of_le_one_left bot_le (by exact_mod_cast normalizerInv_le_one))
    _≤_:=by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤2*r)]
      rw [lintegral_const_mul _ (by fun_prop)]
      have hh:=mul_le_mul_left' (residual_norm_lintegral w hw) (ENNReal.ofReal (2*r))
      exact hh.trans_eq (by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

#print axioms angular_band
end
end C13Repair
