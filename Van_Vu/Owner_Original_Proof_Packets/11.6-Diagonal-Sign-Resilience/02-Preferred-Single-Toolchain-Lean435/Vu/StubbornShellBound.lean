module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Vu.PortSupport

@[expose] public section

/-!
Exact finite dyadic-layer majorant for sinc kernels. In applications each
sign vector is assigned to its first eligible residual shell; choosing
r = 2^{-1/2} turns a bound proportional to 2^{-j} into the maximum of
2^{-j/2} times the shell cumulative count.
-/
namespace Vu.StubbornShellBound
open Finset
open scoped BigOperators
noncomputable section

theorem geometric_upper (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    (∑ j ∈ range J, r^j) ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).2
  rw [geom_sum_mul_neg]
  have hn : 0 ≤ r^J := pow_nonneg hr _
  linarith

theorem layer_sum_bound {α : Type*} (S : Finset α) (layer : α → ℕ)
    (J : ℕ) (r C M : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (f : α → ℂ)
    (hJ : ∀ x ∈ S, layer x < J)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ C * (r^(layer x))^2)
    (hcard : ∀ j ∈ range J, ((S.filter fun x => layer x = j).card : ℝ) * r^j ≤ M) :
    ‖∑ x ∈ S, f x‖ ≤ C*M/(1-r) := by
  classical
  have hmaps : ∀ x ∈ S, layer x ∈ range J := fun x hx => mem_range.mpr (hJ x hx)
  have hgroup (j : ℕ) (hj : j ∈ range J) :
      (∑ x ∈ S.filter (fun x => layer x = j), ‖f x‖) ≤ C*M*r^j := by
    calc
      _ ≤ ∑ _x ∈ S.filter (fun x => layer x = j), C * (r^j)^2 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx',he⟩ := mem_filter.mp hx
        simpa [he] using hf x hx'
      _ = (C*r^j) * (((S.filter fun x => layer x = j).card : ℝ) * r^j) := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ (C*r^j)*M := mul_le_mul_of_nonneg_left (hcard j hj)
        (mul_nonneg hC (pow_nonneg hr _))
      _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ S, ‖f x‖ := norm_sum_le _ _
    _ = ∑ j ∈ range J, ∑ x ∈ S.filter (fun x => layer x = j), ‖f x‖ :=
      (sum_fiberwise_of_maps_to hmaps (fun x => ‖f x‖)).symm
    _ ≤ ∑ j ∈ range J, C*M*r^j := sum_le_sum hgroup
    _ = C*M*(∑ j ∈ range J, r^j) := (mul_sum _ _ _).symm
    _ ≤ C*M*(1/(1-r)) :=
      mul_le_mul_of_nonneg_left (geometric_upper r hr hr1 J) (mul_nonneg hC hM)
    _ = _ := by ring

#print axioms geometric_upper
#print axioms layer_sum_bound
end
end Vu.StubbornShellBound
