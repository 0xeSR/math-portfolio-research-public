import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-!
# Finite matrix identities for the charged determinant phase flow

These are the matrix trace identities used in the lifted HHW rotation,
including the deterministic central-energy Wick constants. No Gaussian
distribution, stationarity, or sign-independence theorem is asserted here.
-/

namespace Vu.DefectChargedFlow

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutator part of the inverse derivative has zero logarithmic
determinant trace; the quadratic part contributes 2 tr(DM). -/
theorem logarithmic_derivative_trace
    (M N Z D : Matrix ι ι ℂ)
    (hNM : N*M = 1) (hMN : M*N = 1) :
    Matrix.trace (N*(Z*M-M*Z+(2:ℂ)•(M*D*M))) =
      2*Matrix.trace (D*M) := by
  have h1 : Matrix.trace (N*(Z*M)) = Matrix.trace Z := by
    rw [← mul_assoc, Matrix.trace_mul_comm (N*Z) M, ← mul_assoc, hMN, one_mul]
  have h2 : Matrix.trace (N*(M*Z)) = Matrix.trace Z := by
    rw [← mul_assoc, hNM, one_mul]
  have h3 : N*(M*D*M) = D*M := by
    rw [← mul_assoc, ← mul_assoc, hNM, one_mul]
  rw [mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub, h1, h2,
    sub_self, zero_add, mul_smul_comm, h3, Matrix.trace_smul]
  rfl

end General

def J : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]

def D : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,-1]

def Z : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0]

theorem central_commutator : Z*J-J*Z=(2:ℂ)•D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,J,D,Matrix.mul_apply,Fin.sum_univ_succ]

theorem central_commutator_trace : Matrix.trace (D*(Z*J-J*Z)) = 8 := by
  rw [central_commutator, mul_smul_comm, Matrix.trace_smul]
  norm_num [D,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

def center (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a,b,0,0;b,a,0,0;0,0,a,b;0,0,b,a]

theorem center_conjugation (a b : ℂ) : D*center a b*D = center a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D,center,Matrix.mul_apply,Fin.sum_univ_succ]

theorem center_wick_trace (a b : ℂ) :
    Matrix.trace (D*center a b*D*center a b) = 4*a^2-4*b^2 := by
  rw [center_conjugation]
  simp [center,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem central_calibration (d sigma s : ℝ) (hd : d ≠ 0)
    (hs : sigma^2 = (d-1)/d^2) :
    8/d+2*(4*(sigma*s)^2-4/d^2) = 8*sigma^2*(s^2+1) := by
  have H : 8/d-8/d^2 = 8*sigma^2 := by rw [hs]; field_simp [hd] <;> ring
  calc
    _ = 8*sigma^2*s^2+(8/d-8/d^2) := by ring
    _ = _ := by rw [H]; ring

#print axioms logarithmic_derivative_trace
#print axioms central_commutator
#print axioms central_commutator_trace
#print axioms center_conjugation
#print axioms center_wick_trace
#print axioms central_calibration

end Vu.DefectChargedFlow
