import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace R186Closure

/-- The deterministic transfer exponent closes the two competing scale requirements. -/
theorem transfer_exponent (d s : ℝ) (hd : 1 ≤ d) (hs : 0 < s) (hs2 : s ≤ 1/2) :
    let k := s^2 / (s^2 + 4*d)
    0 < k ∧ k < s ∧ 1 - k = k * (4*d/s^2) ∧ k * (1 + 4*d/s^2) = 1 := by
  dsimp
  have hp : 0 < s^2 + 4*d := by nlinarith
  have hsSq : 0 < s^2 := sq_pos_of_pos hs
  have hdif : s^2 < s * (s^2 + 4*d) := by
    have h₁ : s*s ≤ s*(1/2) := mul_le_mul_of_nonneg_left hs2 hs.le
    have h₂ : 4*s ≤ 4*d*s := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) hs.le]
    have h₃ : 0 ≤ s*s^2 := mul_nonneg hs.le (sq_nonneg s)
    nlinarith
  have hDen : s^2 + 4*d ≠ 0 := ne_of_gt hp
  have hS : s ≠ 0 := ne_of_gt hs
  refine ⟨div_pos hsSq hp, (div_lt_iff₀ hp).2 hdif, ?_, ?_⟩
  · field_simp
    ring
  · field_simp

/-- The cell partition exponent overwhelms the concentration threshold. -/
theorem cell_exponents (d q gamma : ℝ) (hd : 0 < d) (hq : q < d)
    (_hg : 0 ≤ gamma) (hg8 : gamma ≤ 1/8) :
    let a := (d-q)/(2*d)
    let beta := gamma*(d-q)/4
    d*gamma*a = 2*beta ∧ q ≤ d*(1-a)-beta := by
  dsimp
  have hd0 : d ≠ 0 := ne_of_gt hd
  constructor
  · field_simp
    ring
  · have hEq : d*(1-(d-q)/(2*d)) = (d+q)/2 := by
      field_simp
      ring
    rw [hEq]
    have hm : gamma*(d-q) ≤ (1/8)*(d-q) :=
      mul_le_mul_of_nonneg_right hg8 (sub_nonneg.mpr hq.le)
    nlinarith

/-- The plateau rearrangement after the variance-contraction estimate. -/
theorem plateau_rearrange (a b delta delta0 e : ℝ) (ha : 0 ≤ a)
    (hdelta0 : 0 < delta0) (hdelta01 : delta0 ≤ 1)
    (hdelta : delta ≤ delta0/4) (he : 0 ≤ e) (he' : e ≤ delta0/4)
    (hb : b ≤ (1+delta)*a + e*b) :
    b ≤ (1+delta0)*a := by
  have hpos : 0 < 1-e := by linarith
  have heprod : e*delta0 ≤ e := by
    have hh := mul_le_mul_of_nonneg_left hdelta01 he
    simpa using hh
  have hc : 1+delta ≤ (1-e)*(1+delta0) := by nlinarith
  have hb' : (1-e)*b ≤ (1+delta)*a := by nlinarith
  have hmult := mul_le_mul_of_nonneg_right hc ha
  have hgoal : (1-e)*b ≤ (1-e)*((1+delta0)*a) := by
    calc
      _ ≤ (1+delta)*a := hb'
      _ ≤ ((1-e)*(1+delta0))*a := hmult
      _ = _ := by ring
  by_contra hn
  exact (not_lt_of_ge hgoal) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpos)

/-- A near-maximizer with nearly uniform local upper bounds has local lower mass. -/
theorem partition_mass (a v eps mass : ℝ) (ha : 0 ≤ a)
    (he : eps ≤ v/12)
    (hm : (1-2*eps)*a - (1-v)*(1+eps)*a ≤ mass)
    (hv : 0 ≤ v) (he0 : 0 ≤ eps) :
    3*a*v/4 ≤ mass := by
  have h₁ : 3*eps*a ≤ a*v/4 := by
    have hh := mul_le_mul_of_nonneg_right he ha
    nlinarith
  have h₂ : 0 ≤ v*eps*a := mul_nonneg (mul_nonneg hv he0) ha
  nlinarith

/-- Explicit retained forcing margin in the shifted supersolution test. -/
theorem retained_margin (E nu f_y f_x err val : ℝ)
    (_hE : 0 < E) (_hnu : 0 < nu)
    (hf : f_x ≤ f_y + nu*E/8)
    (herr : err ≤ 3*nu*E/8)
    (hval : f_y+nu*E-err ≤ val) :
    f_x + nu*E/2 ≤ val := by linarith

end R186Closure
#print axioms R186Closure.transfer_exponent
#print axioms R186Closure.cell_exponents
#print axioms R186Closure.plateau_rearrange
#print axioms R186Closure.partition_mass
#print axioms R186Closure.retained_margin
