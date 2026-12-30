import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
open BigOperators Finset Matrix
namespace SparseDiag
noncomputable section
abbrev M (n:ℕ):=Matrix (Fin n) (Fin n) ℝ
def perturb (B:M n)(g:Fin n→ℝ):M n:=B+Matrix.diagonal g
def minor (B:M (n+1)):M n:=B.submatrix Fin.succ Fin.succ

theorem minor_perturb (B:M (n+1))(t:ℝ)(g:Fin n→ℝ):
  (perturb B (Fin.cons t g)).submatrix Fin.succ Fin.succ=perturb (minor B) g:=by
  ext i j
  by_cases h:i=j
  · subst j; simp [perturb,minor,Matrix.diagonal_apply]
  · simp [perturb,minor,Matrix.diagonal_apply,h,Fin.succ_inj]

theorem det_affine (B:M (n+1))(t:ℝ)(g:Fin n→ℝ):
  (perturb B (Fin.cons t g)).det=(perturb B (Fin.cons 0 g)).det+t*(perturb (minor B) g).det:=by
  rw [Matrix.det_succ_row_zero,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have hz (s:ℝ): (perturb B (Fin.cons s g)).submatrix Fin.succ ((0:Fin (n+1)).succAbove)=perturb (minor B) g:=by
    simpa using minor_perturb B s g
  rw [hz t,hz 0]
  have ht(j:Fin n):
    (perturb B (Fin.cons t g)).submatrix Fin.succ j.succ.succAbove=
    (perturb B (Fin.cons 0 g)).submatrix Fin.succ j.succ.succAbove:=by
    ext i k
    simp [perturb,Matrix.diagonal_apply]
  simp_rw [ht]
  have hn (j:Fin n): (0:Fin (n+1))≠j.succ:=by intro h; have hh:=congrArg Fin.val h; simp at hh
  simp [perturb,Matrix.diagonal_apply,hn]
  ring
#print axioms det_affine
end
end SparseDiag
