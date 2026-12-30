import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic
/-! Second-order geometric remainder of the real log norm. In particular
the signed correction is Re(w^2), not |w|^2: conjugated terms cannot
contaminate the physical drift. -/
noncomputable section
open scoped BigOperators
namespace Vu.DefectActualPhysicalLogTaylor
theorem second (w:ℂ) (h:‖w‖≤1/2):
    |Real.log ‖1+w‖-w.re|≤‖w‖^2 ∧
    |Real.log ‖1+w‖-(w-w^2/2).re|≤‖w‖^3:=by
  have h1:‖w‖<1:=by linarith
  have hrec:(1-‖w‖)⁻¹≤2:=by
    rw [←one_div,div_le_iff₀ (by linarith : 0<1-‖w‖)];linarith
  have ha:=Complex.norm_log_one_add_sub_self_le h1
  have hb:=Complex.norm_log_sub_logTaylor_le 2 h1
  have hT:Complex.logTaylor 3 w=w-w^2/2:=by
    change Complex.logTaylor (2+1) w=_
    rw [Complex.logTaylor_succ,show (2:ℕ)=1+1 by decide,Complex.logTaylor_succ,show (1:ℕ)=0+1 by decide,Complex.logTaylor_succ,Complex.logTaylor_zero]
    simp;ring
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hb
  rw [hT] at hb
  constructor
  · have hx:=Complex.abs_re_le_norm (Complex.log (1+w)-w)
    rw [Complex.sub_re,Complex.log_re] at hx
    apply hx.trans;apply ha.trans;linarith only [mul_le_mul_of_nonneg_left hrec (sq_nonneg ‖w‖)]
  · have hx:=Complex.abs_re_le_norm (Complex.log (1+w)-(w-w^2/2))
    rw [Complex.sub_re,Complex.log_re] at hx
    apply hx.trans;apply hb.trans
    nlinarith only [mul_le_mul_of_nonneg_left hrec (pow_nonneg (norm_nonneg w) 3),pow_nonneg (norm_nonneg w) 3]
theorem size (w:ℂ) (h:‖w‖≤1/2):|Real.log ‖1+w‖|≤(3/2)*‖w‖:=by
  rw [←Complex.log_re];exact (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_half_le_self h)
#print axioms second
#print axioms size
end Vu.DefectActualPhysicalLogTaylor
