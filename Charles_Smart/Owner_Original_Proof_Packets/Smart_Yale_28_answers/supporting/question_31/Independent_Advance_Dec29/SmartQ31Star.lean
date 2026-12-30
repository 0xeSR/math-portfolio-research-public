import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace SmartQ31

/-- The exact isolated-low-site star eigenvalue lies an order-V⁻¹ distance below 4. -/
theorem star_gap (V s : ℝ) (hV : 4 ≤ V) (hs : 0 < s) (hsq : s^2 = V^2 + 16) :
    let d := (s-V)/2
    0 < d ∧ 2/V ≤ d ∧ d ≤ 4/V ∧ d*(V+d)=4 := by
  dsimp
  have hVp : 0 < V := by linarith
  have hVs : V < s := by
    by_contra h
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (add_nonneg hVp.le hs.le)
    nlinarith
  let d := (s-V)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hprod : d*(V+d)=4 := by dsimp [d]; nlinarith
  have hle : d ≤ 4/V := (le_div_iff₀ hVp).2 (by nlinarith [sq_nonneg d])
  have hone : d ≤ 1 := hle.trans ((div_le_iff₀ hVp).2 (by linarith))
  have hdV : d ≤ V := by linarith
  have hsq' : d^2 ≤ d*V := by
    nlinarith [mul_le_mul_of_nonneg_left hdV hd.le]
  have hlo : 2/V ≤ d := (div_le_iff₀ hVp).2 (by nlinarith)
  exact ⟨hd,hlo,hle,hprod⟩

/-- The five-site star has exact center and four equal leaf equations. -/
theorem star_eigenvalue (V d : ℝ) (h : d*(V+d)=4) :
    let b := d/4
    let E := 4-d
    4-4*b=E ∧ (V+4)*b-1=E*b := by
  dsimp
  constructor
  · ring
  · nlinarith

/-- Arithmetic required by the high-disorder Schur complement bound. -/
theorem schur_margin (V e A : ℝ) (hV : 0 < V) (_he : 0 ≤ e)
    (hA : 64*e^2 ≤ A) :
    A/V - 32*e^2/V ≥ A/(2*V) := by
  have h : 32*e^2 ≤ A/2 := by linarith
  have h' := div_le_div_of_nonneg_right h hV.le
  have hEq : (A/2)/V = A/(2*V) := by
    field_simp
  rw [hEq] at h'
  have hEq2 : A/V = 2*(A/(2*V)) := by field_simp
  linarith

end SmartQ31
#print axioms SmartQ31.star_gap
#print axioms SmartQ31.star_eigenvalue
#print axioms SmartQ31.schur_margin
