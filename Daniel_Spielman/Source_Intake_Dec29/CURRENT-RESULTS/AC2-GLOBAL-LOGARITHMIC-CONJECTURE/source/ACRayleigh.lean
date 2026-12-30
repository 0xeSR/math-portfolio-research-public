import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace ACRayleigh

/-- Algebraic Rayleigh bounds in a positive generalized eigenbasis.  In
    applications the common Laplacian kernel is first quotiented out
    and the reference form is whitened; the spectral theorem supplies
    this expansion in orthonormal eigenvectors. -/
theorem quotient_bounds {ι : Type*} [Fintype ι] (lam c : ι → ℝ) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ lam i) (hhi : ∀ i, lam i ≤ hi)
    (hden : 0 < ∑ i, (c i)^2) :
    lo ≤ (∑ i, lam i*(c i)^2)/(∑ i, (c i)^2) ∧
    (∑ i, lam i*(c i)^2)/(∑ i, (c i)^2) ≤ hi := by
  constructor
  · apply (le_div_iff₀ hden).2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · apply (div_le_iff₀ hden).2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
    
/-- If one quotient is 1 and a witness quotient is small, the relative
    condition number is at least the inverse of the small upper bound. -/
theorem condition_from_small_quotient (lo hi q η : ℝ)
    (hlo : 0 < lo) (hhi : 1 ≤ hi) (hle : lo ≤ q) (hq : q ≤ η)
    (hη : 0 < η) : 1/η ≤ hi/lo := by
  apply (div_le_div_iff₀ hη hlo).2
  calc
    1*lo = lo := one_mul _
    _ ≤ η := le_trans hle hq
    _ ≤ hi*η := by nlinarith [mul_le_mul_of_nonneg_right hhi hη.le]

theorem condition_from_large_quotient (lo hi q K : ℝ)
    (hlo : 0 < lo) (hlo1 : lo ≤ 1) (hhi : q ≤ hi) (hq : K ≤ q) (hK : 0 ≤ K) :
    K ≤ hi/lo := by
  apply (le_div_iff₀ hlo).2
  calc
    K*lo ≤ K*1 := mul_le_mul_of_nonneg_left hlo1 hK
    _ = K := mul_one _
    _ ≤ hi := le_trans hq hhi

#print axioms quotient_bounds
#print axioms condition_from_small_quotient
#print axioms condition_from_large_quotient
end ACRayleigh
