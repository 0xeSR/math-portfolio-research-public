import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace TwoLocalStabilizer
open Finset

theorem robustness_from_test (A s r : ℝ) (hs : 0<s) (h : A≤(1+r)*s) : A/s-1≤r := by
  have hh := (div_le_iff₀ hs).2 h
  linarith

theorem signed_cost_from_test {I : Type*} (S : Finset I) (c a : I→ℝ) (s A : ℝ)
    (hs : 0<s) (ha0 : ∀i∈S,0≤a i) (ha1 : ∀i∈S,a i≤s)
    (hc : ∑i∈S,c i=1) (hA : A=∑i∈S,c i*a i) :
    2*A/s-1≤∑i∈S,|c i| := by
  have h : ∑i∈S,c i*a i≤∑i∈S,(s/2)*(|c i|+c i) := by
    apply sum_le_sum
    intro i hi
    by_cases hci:0≤c i
    · rw [abs_of_nonneg hci]
      nlinarith [mul_le_mul_of_nonneg_left (ha1 i hi) hci]
    · have hci' : c i≤0 := le_of_not_ge hci
      rw [abs_of_nonpos hci']
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hci' (ha0 i hi)]
  simp_rw [mul_add,sum_add_distrib,←mul_sum,hc] at h
  rw [←hA] at h
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ hs).2
  nlinarith

theorem heralded_resource_bound (p A Ab e R s : ℝ) (hp : 0≤p) (haccept : A-e≤Ab) (hbranch : p*Ab≤R*s) :
    p*(A-e)≤R*s := (mul_le_mul_of_nonneg_left haccept hp).trans hbranch

#print axioms robustness_from_test
#print axioms signed_cost_from_test
#print axioms heralded_resource_bound
end TwoLocalStabilizer
