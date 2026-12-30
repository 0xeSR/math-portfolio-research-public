import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace ThermalWitness
noncomputable section

theorem thermal_test_separation (p q t s : ℝ) (hp : 1-t≤p) (hq : q≤s) :
    1-t-s≤|p-q| := by
  exact le_trans (by linarith : 1-t-s≤p-q) (le_abs_self _)

theorem robustness_bound (p q r t s : ℝ) (hp : 1-t≤p) (hq : q≤s)
    (hr : 0≤r) (hmix : p≤(1+r)*q) (hs : 0<s) : (1-t)/s-1≤r := by
  have h := mul_le_mul_of_nonneg_left hq (show 0≤1+r by linarith)
  have h' : (1-t)/s≤1+r := (div_le_iff₀ hs).2 (by linarith)
  linarith

theorem signed_decomposition_bound {I : Type*} [Fintype I] (c q : I→ℝ) (p t s : ℝ)
    (hp : 1-t≤p) (hrep : p=∑i,c i*q i) (hq : ∀i,0≤q i ∧ q i≤s)
    (hs : 0<s) : (1-t)/s≤∑i,|c i| := by
  apply (div_le_iff₀ hs).2
  rw [Finset.sum_mul]
  apply le_trans hp
  rw [hrep]
  apply Finset.sum_le_sum
  intro i _
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hq i).1)
    (mul_le_mul_of_nonneg_left (hq i).2 (abs_nonneg _))

theorem postselection_bound (p q a t s : ℝ) (hp : 1-t≤p) (hq : q≤s)
    (ha : 0≤a) (h : a*p≤q) (ht : t<1) : a≤s/(1-t) := by
  apply (le_div_iff₀ (by linarith : 0<1-t)).2
  exact le_trans (mul_le_mul_of_nonneg_left hp ha) (le_trans h hq)

#print axioms thermal_test_separation
#print axioms robustness_bound
#print axioms signed_decomposition_bound
#print axioms postselection_bound
end
end ThermalWitness
