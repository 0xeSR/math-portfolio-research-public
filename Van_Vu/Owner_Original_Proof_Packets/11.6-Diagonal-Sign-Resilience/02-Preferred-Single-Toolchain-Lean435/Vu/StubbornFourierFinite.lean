module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Vu.PortSupport

@[expose] public section

/-! Fourier identities underlying the finite sign average. The Gaussian
identity is supplied by Mathlib; this file verifies finite-sum exchange
and the product expansion into sign assignments. It does not yet verify
the far-frequency moment estimates. -/
namespace Vu.StubbornFourierFinite
open MeasureTheory Finset Complex
open scoped BigOperators
noncomputable section

theorem finite_gaussian_transform {ι : Type*} (S : Finset ι)
    (b : ℂ) (hb : 0 < b.re) (t : ι → ℂ) :
    (∫ x : ℝ, ∑ j ∈ S, Complex.exp (I * t j * x) *
        Complex.exp (-b * (x : ℂ)^2)) =
      ∑ j ∈ S, ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-(t j)^2 / (4 * b)) := by
  have hint : ∀ j ∈ S, Integrable (fun x : ℝ =>
      Complex.exp (I * t j * x) * Complex.exp (-b * (x : ℂ)^2)) := by
    intro j _
    convert integrable_cexp_quadratic hb (I * t j) 0 using 1
    ext x
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [integral_finset_sum S hint]
  apply sum_congr rfl
  intro j _
  exact fourierIntegral_gaussian hb (t j)

def signed (s : Bool) (z : ℂ) : ℂ := if s then z else -z

theorem finite_sign_product {n : ℕ} (z : Fin n → ℂ) :
    (∏ i, (Complex.exp (z i) + Complex.exp (-z i))) =
      ∑ s : Fin n → Bool, Complex.exp (∑ i, signed (s i) (z i)) := by
  have h : ∀ w : ℂ, Complex.exp w + Complex.exp (-w) =
      ∑ b : Bool, Complex.exp (signed b w) := by
    intro w
    simp [Fintype.sum_bool, signed, add_comm]
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [Complex.exp_sum]


/-- Explicit normalized Gaussian Fourier kernel at variance n. -/
theorem gaussian_density_fourier (n x : ℝ) (hn : 0 < n) :
    (∫ θ : ℝ, Complex.exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * θ) *
      Complex.exp (-((2 * Real.pi^2 * n : ℝ) : ℂ) * (θ : ℂ)^2)) =
    ((1 / Real.sqrt (2 * Real.pi * n) * Real.exp (-x^2 / (2*n)) : ℝ) : ℂ) := by
  let b : ℂ := ((2 * Real.pi^2 * n : ℝ) : ℂ)
  let t : ℂ := ((2 * Real.pi * x : ℝ) : ℂ)
  have hb : 0 < b.re := by
    change 0 < ((2*Real.pi^2*n : ℝ) : ℂ).re
    simp only [Complex.ofReal_re]
    positivity
  change _ = _
  have h := fourierIntegral_gaussian hb t
  change (∫ θ : ℝ, Complex.exp (I * t * θ) *
      Complex.exp (-b * (θ : ℂ)^2)) = _
  rw [h]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : (Real.pi : ℂ) / b = ((1/(2 * Real.pi * n) : ℝ) : ℂ) := by
    dsimp [b]
    push_cast
    field_simp [hπ, hn'] <;> ring
  have hexp : -(t^2) / (4*b) = ((-x^2/(2*n):ℝ):ℂ) := by
    dsimp [b,t]
    push_cast
    field_simp [hπ, hn'] <;> ring
  have hhalf : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [ha, hexp, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ 1/(2*Real.pi*n)) (1/2 : ℝ)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]


theorem gaussian_sign_transform {n : ℕ} (b a : ℂ) (hb : 0 < b.re)
    (z : Fin n → ℂ) :
    (∫ θ : ℝ, (∏ i, (Complex.exp (I * z i * θ) +
        Complex.exp (-(I * z i * θ)))) * Complex.exp (I * a * θ) *
        Complex.exp (-b * (θ : ℂ)^2)) =
      ∑ s : Fin n → Bool, ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-(a + ∑ i, signed (s i) (z i))^2 / (4 * b)) := by
  calc
    _ = ∫ θ : ℝ, ∑ s : Fin n → Bool,
        Complex.exp (I * (a + ∑ i, signed (s i) (z i)) * θ) *
          Complex.exp (-b * (θ : ℂ)^2) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [finite_sign_product]
      simp_rw [Finset.sum_mul]
      apply sum_congr rfl
      intro s _
      rw [← Complex.exp_add]
      congr 2
      have hsign : ∀ i : Fin n,
          signed (s i) (I * z i * θ) = I * signed (s i) (z i) * θ := by
        intro i
        cases hs : s i <;> simp [signed, hs]
      simp_rw [hsign]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ = _ := finite_gaussian_transform univ b hb
      (fun s : Fin n → Bool => a + ∑ i, signed (s i) (z i))

#print axioms gaussian_sign_transform

#print axioms gaussian_density_fourier

#print axioms finite_gaussian_transform
#print axioms finite_sign_product
end
end Vu.StubbornFourierFinite
