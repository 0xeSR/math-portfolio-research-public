import SpielmanApproxEigen
import SpielmanDiagonalGapAlgebra
import SpielmanGaussianModel
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
open Matrix Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal ENNReal
namespace DiagonalGap
open SmoothedGaussian

lemma basis_norm {n : ℕ} (i : Fin n) : ‖basisVec i‖=1 := by
  have h : ‖basisVec i‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [basisVec, ite_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using h : ‖basisVec i‖^2=(1:ℝ)^2)).resolve_right
    (by linarith [norm_nonneg (basisVec i)])

lemma gaussian_scalar_tail (v : ℝ≥0) (R : ℝ) (hR : 0<R) :
    (gaussianReal 0 v).real {t : ℝ | R≤|t|} ≤ (v:ℝ)/R^2 := by
  have h := meas_ge_le_variance_div_sq (μ:=gaussianReal 0 v) (memLp_id_gaussianReal (μ:=0) (v:=v) 2) hR
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at h
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))

lemma coord_law {n : ℕ} (v : ℝ≥0) (i : Fin n) :
    (isotropic (ι:=Fin n) v).map (fun x : W n => x i) = gaussianReal 0 v := by
  have h := normal_coord_gaussian v (basisVec i) (basis_norm i)
  have he : normalCoord (basisVec i) = (fun x : W n => x i) := by
    funext x
    exact inner_basis_right i x
  rwa [he] at h

lemma coord_tail {n : ℕ} (v : ℝ≥0) (i : Fin n) (R : ℝ) (hR : 0<R) :
    (isotropic (ι:=Fin n) v).real {d | R≤|d i|} ≤ (v:ℝ)/R^2 := by
  have h := gaussian_scalar_tail v R hR
  rw [← coord_law v i, Measure.real, Measure.map_apply (by fun_prop) (by
    exact measurableSet_le measurable_const measurable_id.abs)] at h
  exact h

theorem max_coord_tail {n : ℕ} (v : ℝ≥0) (R : ℝ) (hR : 0<R) :
    (isotropic (ι:=Fin n) v).real {d | ∃ i : Fin n, R≤|d i|} ≤ n*(v:ℝ)/R^2 := by
  have he : {d : W n | ∃ i : Fin n, R≤|d i|} = ⋃ i : Fin n, {d | R≤|d i|} := by ext d; simp
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, (isotropic (ι:=Fin n) v).real {d | R≤|d i|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (v:ℝ)/R^2 := sum_le_sum (fun i _ => coord_tail v i R hR)
    _ = _ := by simp [nsmul_eq_mul,mul_div_assoc]

lemma eigenvalue_entry_bound {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hB : 0≤B) (hA : ∀ i j, |A i j|≤B)
    (u : W n) (hu : ‖u‖=1) (l : ℝ) (he : applyMat A u=l•u) :
    |l|≤(n:ℝ)^2*B := by
  obtain ⟨i,hi⟩ := exists_large_coordinate hn u hu
  have hcoord : ∀ j, |u j|≤1 := by
    intro j
    simpa [Real.norm_eq_abs,hu] using PiLp.norm_apply_le u j
  have he' := congrArg (fun v : W n => v i) he
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) A u).ofLp i = l*u i at he'
  rw [Matrix.ofLp_toEuclideanCLM] at he'
  change (∑ j, A i j*u j) = l*u i at he'
  have hsum : |l| * |u i|≤n*B := by
    rw [← abs_mul,← he']
    calc
      _ ≤ ∑ j, |A i j*u j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, B := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        exact (mul_le_mul (hA i j) (hcoord j) (abs_nonneg _) hB).trans_eq (mul_one B)
      _ = _ := by simp [nsmul_eq_mul]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left hi (abs_nonneg l)
  have hdiv : |l|/n ≤ n*B := by simpa [div_eq_mul_inv] using hh.trans hsum
  apply (div_le_iff₀ hn').mp at hdiv
  convert hdiv using 1 <;> ring

#print axioms max_coord_tail
#print axioms eigenvalue_entry_bound
end DiagonalGap
