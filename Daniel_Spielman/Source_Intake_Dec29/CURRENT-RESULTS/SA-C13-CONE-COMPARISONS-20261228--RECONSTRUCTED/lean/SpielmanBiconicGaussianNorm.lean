import SpielmanGaussianModel
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory SmoothedGaussian
open scoped ENNReal NNReal
namespace BiconicSmoothed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma coordinate_map (v : ℝ≥0) (i : ι) :
    (isotropic v).map (fun g : E ι=>g i)=gaussianReal 0 v := by
  have h := normal_coord_gaussian v (EuclideanSpace.single i (1:ℝ)) (by simp)
  have he : normalCoord (EuclideanSpace.single i (1:ℝ))=fun g : E ι=>g i := by
    funext g
    unfold normalCoord
    rw [PiLp.inner_apply]
    change (∑ j : ι,EuclideanSpace.single i (1:ℝ) j*g j)=g i
    simp [EuclideanSpace.single_apply,ite_mul]
  rwa [he] at h

lemma coordinate_sq_lintegral (v : ℝ≥0) (i : ι) :
    (∫⁻ g : E ι,ENNReal.ofReal ((g i)^2) ∂isotropic v)=(v:ℝ≥0∞) := by
  rw [←lintegral_map (f:=fun x : ℝ=>ENNReal.ofReal (x^2)) (by fun_prop) (by fun_prop : Measurable (fun g : E ι=>g i)),coordinate_map]
  have hi : Integrable (fun x : ℝ=>x^2) (gaussianReal 0 v) := by
    exact (memLp_id_gaussianReal (μ:=0) (v:=v) 2).integrable_sq
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>sq_nonneg _)]
  have hh := variance_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hh
  simp only [id_eq,integral_id_gaussianReal] at hh
  simp only [id_eq,sub_zero] at hh
  rw [hh]
  exact ENNReal.ofReal_coe_nnreal

theorem frobenius_second_moment (v : ℝ≥0) :
    (∫⁻ g : E ι,ENNReal.ofReal (‖g‖^2) ∂isotropic v)=(Fintype.card ι:ℝ≥0∞)*(v:ℝ≥0∞) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  rw [lintegral_finset_sum]
  · simp [coordinate_sq_lintegral,Finset.sum_const,nsmul_eq_mul]
  · intro i _
    fun_prop

#print axioms frobenius_second_moment
end BiconicSmoothed
