import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace SmartR182Stress

/-- Exact midpoint slack in one scalar coordinate, used componentwise. -/
theorem midpoint_sq (x y b : ℝ) :
    ((x+y)/2-b)^2 = ((x-b)^2+(y-b)^2)/2-(x-y)^2/4 := by ring

/-- Strict separation from a positive squared nearest-pair gap. -/
theorem separation_gap (aa bb ab : ℝ)
    (h : 0 < aa+bb-2*ab) : ab-bb < aa-ab := by linarith

/-- Equilibrium cancels the stress work on free-vertex shifts.
The algebra applies separately to every target coordinate. -/
theorem equilibrium_work {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (p : E → ℝ) (w : V → ℝ)
    (eqb : ∀ v, w v ≠ 0 → 
      (∑ e : E, if dst e = v then p e else 0) =
      (∑ e : E, if src e = v then p e else 0)) :
    (∑ e : E, p e * (w (dst e)-w (src e))) = 0 := by
  classical
  have t (f : E → V) : (∑ e : E, p e * w (f e)) =
      ∑ v : V, w v * (∑ e : E, if f e = v then p e else 0) := by
    calc
      _ = ∑ e : E, ∑ v : V, w v * (if f e = v then p e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [show (∑ v : V, w v * (if f e = v then p e else 0)) =
            ∑ v : V, if f e = v then w v * p e else 0 by
              apply Finset.sum_congr rfl
              intro v hv
              split_ifs <;> simp]
        rw [show (∑ v : V, if f e = v then w v * p e else 0) =
            ∑ v : V, if v = f e then w v * p e else 0 by
              apply Finset.sum_congr rfl
              intro v hv
              by_cases heq : v = f e <;> simp [heq, eq_comm]]
        simp [mul_comm]
      _ = ∑ v : V, ∑ e : E, w v * (if f e = v then p e else 0) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, t]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : w v = 0
  · simp [h]
  · rw [eqb v h]

/-- Exact bound on principal direction leakage from spectral energy gap,
given the usual spectral decomposition and the norm upper bound. -/
theorem spectral_loss (lam na gap e : ℝ)
    
    (hgap : gap*e ≤ lam^2-na^2) :
    gap*e ≤ 2*lam*(lam-na) := by
  nlinarith [sq_nonneg (lam-na)]

/-- Angular target alignment after norm-square expansion. -/
theorem image_loss (lam zsq bz distSq : ℝ)
    (hl : 0 < lam) (hz : zsq ≤ 1)
    (hd : distSq = 1+zsq-2*bz) :
    lam*distSq ≤ 2*lam*(1-bz) := by
  rw [hd]
  nlinarith [mul_le_mul_of_nonneg_left hz hl.le]

/-- Total bound on one class of nonnegative witness errors. -/
theorem concentration (total part coeff mass delta capMass : ℝ)
    (hcoeff : coeff*mass ≤ part) (hp : part ≤ total) (ht : total < 2*delta*capMass) :
    coeff*mass < 2*delta*capMass := lt_of_le_of_lt (le_trans hcoeff hp) ht

/-- Relative cap mass is strictly positive for a strict witness. -/
theorem positive_cap_mass (total delta capMass : ℝ)
    (ht : 0 ≤ total) (hd : 0 < delta) (h : total < 2*delta*capMass) :
    0 < capMass := by
  by_contra! hc
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*delta by linarith) hc
  linarith

/-- Weighted compression sums only over arclength inside the cap. -/
theorem compression_budget {E : Type*} [Fintype E]
    (force saved inside : E → ℝ) (delta : ℝ)
    (hforce : ∀ e, 0 ≤ force e)
    (hcap : ∀ e, saved e ≤ 2*delta*inside e) :
    (∑ e, force e * saved e) ≤ 2*delta*(∑ e, force e*inside e) := by
  calc
    _ ≤ ∑ e, force e * (2*delta*inside e) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hforce e))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring


#print axioms midpoint_sq
#print axioms separation_gap
#print axioms equilibrium_work
#print axioms spectral_loss
#print axioms image_loss
#print axioms concentration
#print axioms positive_cap_mass
#print axioms compression_budget
end SmartR182Stress
