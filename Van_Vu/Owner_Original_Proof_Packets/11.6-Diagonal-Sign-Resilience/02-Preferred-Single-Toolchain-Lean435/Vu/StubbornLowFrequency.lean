module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Vu.PortSupport

@[expose] public section

/-! Small-angle cosine suppression for the deterministic low-frequency
range of the signed Fourier averaging. -/
namespace Vu.StubbornLowFrequency
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

theorem abs_cos_le_gaussian {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    |Real.cos x| ≤ Real.exp (-(2/Real.pi^2)*x^2) := by
  have hmem : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := abs_le.mp hx
  have hc := Real.cos_nonneg_of_mem_Icc hmem
  rw [abs_of_nonneg hc]
  have hx' : |x| ≤ Real.pi := hx.trans (by linarith [Real.pi_pos])
  calc
    _ ≤ 1 - 2/Real.pi^2*x^2 := Real.cos_le_one_sub_mul_cos_sq hx'
    _ = -(2/Real.pi^2)*x^2 + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

theorem spread_cosine_product {n : ℕ} (z : Fin n → ℝ)
    (S : Finset (Fin n)) (theta nu : ℝ)
    (hnu : 0 ≤ nu)
    (hangle : ∀ i ∈ S, |theta*z i| ≤ Real.pi/2)
    (hspread : ∀ i ∈ S, nu ≤ |z i|) :
    (∏ i, |Real.cos (theta*z i)|) ≤
      Real.exp (-(2/Real.pi^2)*theta^2*(S.card : ℝ)*nu^2) := by
  classical
  let w : Fin n → ℝ := fun i => |Real.cos (theta*z i)|
  have hdrop : ∏ i ∈ univ \ S, w i ≤ 1 :=
    prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one _)
  have hspos : 0 ≤ ∏ i ∈ S, w i := prod_nonneg (fun i _ => abs_nonneg _)
  have hsq : (S.card : ℝ)*nu^2 ≤ ∑ i ∈ S, (z i)^2 := by
    calc
      _ = ∑ _i ∈ S, nu^2 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have h := mul_le_mul (hspread i hi) (hspread i hi) hnu (abs_nonneg _)
        nlinarith [sq_abs (z i)]
  calc
    _ = (∏ i ∈ univ \ S, w i) * ∏ i ∈ S, w i :=
      (prod_sdiff (subset_univ S)).symm
    _ ≤ 1 * ∏ i ∈ S, w i := mul_le_mul_of_nonneg_right hdrop hspos
    _ = ∏ i ∈ S, w i := one_mul _
    _ ≤ ∏ i ∈ S, Real.exp (-(2/Real.pi^2)*(theta*z i)^2) :=
      prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i hi => abs_cos_le_gaussian (hangle i hi))
    _ = Real.exp (-(2/Real.pi^2)*theta^2 * ∑ i ∈ S, (z i)^2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ (2/Real.pi^2)*theta^2 := by positivity
      have hh := mul_le_mul_of_nonneg_left hsq hcoef
      linarith


theorem low_frequency_integral_bound {n : ℕ} (z : Fin n → ℝ)
    (S : Finset (Fin n)) (cutoff nu : ℝ) (hS : S.Nonempty) (hnu : 0 < nu)
    (hangle : ∀ θ ∈ Set.Icc (-cutoff) cutoff, ∀ i ∈ S,
      |θ * z i| ≤ Real.pi/2)
    (hspread : ∀ i ∈ S, nu ≤ |z i|) :
    (∫ θ in Set.Icc (-cutoff) cutoff, ∏ i, |Real.cos (θ*z i)|) ≤
      Real.sqrt (Real.pi / ((2/Real.pi^2)*(S.card:ℝ)*nu^2)) := by
  let b := (2/Real.pi^2)*(S.card:ℝ)*nu^2
  have hcard : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hb : 0 < b := by dsimp [b]; positivity
  have hfi : IntegrableOn (fun θ : ℝ => ∏ i, |Real.cos (θ*z i)|)
      (Set.Icc (-cutoff) cutoff) :=
    (by fun_prop : Continuous (fun θ : ℝ => ∏ i, |Real.cos (θ*z i)|)).integrableOn_Icc
  have hgi := integrable_exp_neg_mul_sq hb
  calc
    _ ≤ ∫ θ in Set.Icc (-cutoff) cutoff, Real.exp (-b*θ^2) := by
      apply setIntegral_mono_on hfi hgi.integrableOn measurableSet_Icc
      intro θ hθ
      have h := spread_cosine_product z S θ nu hnu.le (hangle θ hθ) hspread
      have he : -(2/Real.pi^2)*θ^2*(S.card:ℝ)*nu^2 = -b*θ^2 := by
        unfold b
        ring
      calc
        _ ≤ Real.exp (-(2/Real.pi^2)*θ^2*(S.card:ℝ)*nu^2) := h
        _ = _ := by rw [he]
    _ ≤ ∫ θ : ℝ, Real.exp (-b*θ^2) :=
      setIntegral_le_integral hgi (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
    _ = _ := integral_gaussian _

#print axioms low_frequency_integral_bound

#print axioms abs_cos_le_gaussian
#print axioms spread_cosine_product
end
end Vu.StubbornLowFrequency
