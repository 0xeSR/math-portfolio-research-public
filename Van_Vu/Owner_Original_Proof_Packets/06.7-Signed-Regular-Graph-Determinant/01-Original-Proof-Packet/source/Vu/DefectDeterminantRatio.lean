import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/- Exact finite rank-update determinant ratios and reversal, followed by
the rank-two log bound. The actual graph switch factorization and
resolvent entry bound are separate graph/analytic inputs. -/
namespace Vu.DefectDeterminantRatio
open Matrix Real
noncomputable section

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem det_ratio (M K : Matrix n n ℂ) (U : Matrix n k ℂ)
    (V : Matrix k n ℂ) (hMK : M*K=1) (hd : M.det ≠ 0) :
    (M+U*V).det/M.det = (1+V*K*U).det := by
  have he : M+U*V=M*(1+(K*U)*V) := by
    rw [mul_add,mul_one,← Matrix.mul_assoc M (K*U) V,
      ← Matrix.mul_assoc M K U,hMK,Matrix.one_mul]
  rw [he,det_mul,mul_div_cancel_left₀ _ hd,det_one_add_mul_comm,
    ← Matrix.mul_assoc]

theorem reversed_ratio_product (M K K' : Matrix n n ℂ) (U : Matrix n k ℂ)
    (V : Matrix k n ℂ) (hK : M*K=1)
    (hK' : (M+U*V)*K'=1) (hd : M.det≠0) (hd' : (M+U*V).det≠0) :
    (1+V*K*U).det*(1+(-V)*K'*U).det=1 := by
  have hrev : M+U*V+U*(-V)=M := by rw [Matrix.mul_neg,add_neg_cancel_right]
  have hr := det_ratio M K U V hK hd
  have hr' := det_ratio (M+U*V) K' U (-V) hK' hd'
  rw [hrev] at hr'
  rw [←hr,←hr']
  field_simp [hd,hd']

omit [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] in
theorem det_two_norm_bound (B : Matrix (Fin 2) (Fin 2) ℂ)
    (R : ℝ) (hR : 0≤R) (he : ∀ i j, ‖B i j‖≤R) :
    ‖B.det‖≤2*R^2 := by
  rw [Matrix.det_fin_two]
  calc
    _ ≤ ‖B 0 0*B 1 1‖+‖B 0 1*B 1 0‖ := norm_sub_le _ _
    _ ≤ R*R+R*R := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (he 0 0) (he 1 1) (norm_nonneg _) hR)
        (mul_le_mul (he 0 1) (he 1 0) (norm_nonneg _) hR)
    _ = _ := by ring

theorem reciprocal_log_bound (D D' : ℂ) (R : ℝ)
    (hDD : D*D'=1) (hD : ‖D‖≤R) (hD' : ‖D'‖≤R) :
    |Real.log ‖D‖|≤Real.log R := by
  have hprod := congrArg norm hDD
  rw [norm_mul,norm_one] at hprod
  have hp : 0<‖D‖ := by
    have h := norm_nonneg D
    by_contra hn
    have hz : ‖D‖=0 := by linarith
    rw [hz,zero_mul] at hprod
    norm_num at hprod
  have hp' : 0<‖D'‖ := by
    have h := norm_nonneg D'
    by_contra hn
    have hz : ‖D'‖=0 := by linarith
    rw [hz,mul_zero] at hprod
    norm_num at hprod
  have hl : log ‖D‖+log ‖D'‖=0 := by
    rw [← log_mul hp.ne' hp'.ne',hprod,log_one]
  have h1 := log_le_log hp hD
  have h2 := log_le_log hp' hD'
  exact abs_le.mpr ⟨by linarith,h1⟩

theorem rank_two_log_bound (B B' : Matrix (Fin 2) (Fin 2) ℂ)
    (R : ℝ) (hR : 0<R) (hrev : B.det*B'.det=1)
    (hb : ∀ i j, ‖B i j‖≤R) (hb' : ∀ i j, ‖B' i j‖≤R) :
    |Real.log ‖B.det‖|≤Real.log (2*R^2) :=
  reciprocal_log_bound _ _ _ hrev
    (det_two_norm_bound B R hR.le hb) (det_two_norm_bound B' R hR.le hb')

theorem logdet_increment (M K : Matrix n n ℂ) (U : Matrix n k ℂ)
    (V : Matrix k n ℂ) (hMK : M*K=1) (hd : M.det≠0)
    (hd' : (M+U*V).det≠0) :
    Real.log ‖(M+U*V).det‖ - Real.log ‖M.det‖ =
      Real.log ‖(1+V*K*U).det‖ := by
  rw [←det_ratio M K U V hMK hd,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hd') (norm_ne_zero_iff.mpr hd)]

/-- Universal rank-two log determinant increment bound from the bounded
entries of the forward and reverse inverse compressions. No assumption
about the sign of the graph determinant is used. -/
theorem rank_two_update_logdet_bound (M K K' : Matrix n n ℂ)
    (U : Matrix n (Fin 2) ℂ) (V : Matrix (Fin 2) n ℂ)
    (hMK : M*K=1) (hMK' : (M+U*V)*K'=1)
    (hd : M.det≠0) (hd' : (M+U*V).det≠0) (R : ℝ) (hR : 0<R)
    (hb : ∀ i j : Fin 2, ‖((1 : Matrix (Fin 2) (Fin 2) ℂ)+V*K*U) i j‖≤R)
    (hb' : ∀ i j : Fin 2, ‖((1 : Matrix (Fin 2) (Fin 2) ℂ)+(-V)*K'*U) i j‖≤R) :
    |Real.log ‖(M+U*V).det‖ - Real.log ‖M.det‖| ≤ Real.log (2*R^2) := by
  rw [logdet_increment M K U V hMK hd hd']
  exact rank_two_log_bound _ _ R hR
    (reversed_ratio_product M K K' U V hMK hMK' hd hd') hb hb'

#print axioms det_ratio
#print axioms reversed_ratio_product
#print axioms det_two_norm_bound
#print axioms reciprocal_log_bound
#print axioms rank_two_log_bound
#print axioms logdet_increment
#print axioms rank_two_update_logdet_bound
end
end Vu.DefectDeterminantRatio
