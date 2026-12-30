import BourgadeHuang.RationalBulk.GaussianBetaDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! The actual Gaussian-beta reference density is quasi-invariant under
translation of all microscopic coordinates, with a dimension-free L²
Radon–Nikodym bound. This is a direct no-fixed-atom route for its vague
limit, without a separate Pfaffian intensity theorem. -/
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Vu.DefectGaussianBulkShift
open BourgadeHuang.RationalBulk

def translated {N : ℕ} (x : Fin N → ℝ) (h : ℝ) : Fin N → ℝ := fun i => x i-h

def rn {N : ℕ} (β h : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp ((β*h/(2*(N:ℝ)))*(∑ i, x i)-β*h^2/4)

private theorem sum_translated_sq {N : ℕ} (x : Fin N → ℝ) (h : ℝ) :
    (∑ i, (translated x h i)^2)=(∑ i, (x i)^2)-2*h*(∑ i, x i)+(N:ℝ)*h^2 := by
  unfold translated
  calc
    _ = ∑ i, ((x i)^2-(2*h)*(x i)+h^2) := Finset.sum_congr rfl (by intros; ring)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp

/-- Actual, unnormalized density translation; holds also at collisions. -/
theorem density_shift {N : ℕ} (hN : 0<N) (β h : ℝ) (x : Fin N → ℝ) :
    gaussianBetaDensity β N (translated x h)=rn β h x * gaussianBetaDensity β N x := by
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold gaussianBetaDensity rn
  rw [sum_translated_sq, ←mul_assoc, ←Real.exp_add]
  have hp : ∀ p : Fin N × Fin N,
      translated x h p.1 - translated x h p.2 = x p.1-x p.2 := by
    intro p; unfold translated; ring
  simp only [hp]
  congr 2
  field_simp; ring

theorem rn_square {N : ℕ} (β h : ℝ) (x : Fin N → ℝ) :
    (rn β h x)^2=Real.exp (β*h^2/2)*rn β (2*h) x := by
  unfold rn
  rw [sq, ←Real.exp_add, ←Real.exp_add]
  congr 1
  ring

/-- Completing the square after translating the actual normalized density
gives a dimension-independent second moment, *not* a moment assumption. -/
theorem rn_sq_integral {N : ℕ} (hN : 0<N) {β : ℝ} (hβ : 0<β) (h : ℝ) :
    (∫ x, (rn β h x)^2 ∂gaussianBetaMeasure β N)=Real.exp (β*h^2/2) := by
  rw [gaussianBetaMeasure_integral hβ hN]
  simp only [smul_eq_mul]
  have heq (x : Fin N → ℝ) : gaussianBetaDensity β N x * rn β h x ^ 2 =
      Real.exp (β*h^2/2)*gaussianBetaDensity β N (translated x (2*h)) := by
    rw [rn_square, density_shift hN]; ring
  simp_rw [heq]
  rw [integral_const_mul]
  have htrans : (∫ x : Fin N → ℝ, gaussianBetaDensity β N (translated x (2*h))) =
      gaussianBetaPartition β N := by
    unfold gaussianBetaPartition
    exact integral_sub_right_eq_self (μ := volume) (gaussianBetaDensity β N) (fun _ : Fin N => 2*h)
  rw [htrans]
  rw [mul_left_comm, inv_mul_cancel₀ (gaussianBetaPartition_pos hβ hN).ne', mul_one]

#print axioms density_shift
#print axioms rn_sq_integral
end Vu.DefectGaussianBulkShift
