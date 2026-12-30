import SpielmanQRRecoveryReal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix
namespace QRRecovery
noncomputable section

def matrix (A:Mat) : Matrix (Fin 2) (Fin 2) ℝ := !![A.a,A.b;A.c,A.d]
def Q (A:Mat) : Matrix (Fin 2) (Fin 2) ℝ := 
  !![A.a / Real.sqrt (rowSq A), A.c / Real.sqrt (rowSq A);
     A.c / Real.sqrt (rowSq A), -A.a / Real.sqrt (rowSq A)]
def R (A:Mat) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (rowSq A), (A.a*A.b+A.c*A.d)/Real.sqrt (rowSq A);
     0,-det A/Real.sqrt (rowSq A)]

theorem factor (A:Mat) (hc:0<A.c) (hd:det A<0) :
    (Q A)ᵀ * Q A = 1 ∧ Q A * R A = matrix A ∧
    R A 1 0=0 ∧ 0<R A 0 0 ∧ 0<R A 1 1 ∧ R A * Q A=matrix (step A) := by
  have hr := rowSq_pos A hc
  have hs := Real.sqrt_pos.2 hr
  have hsq := Real.sq_sqrt hr.le
  have hsq' : (Real.sqrt (rowSq A))^2=A.a^2+A.c^2 := hsq
  have hn := ne_of_gt hs
  refine ⟨?_,?_,rfl,hs,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hn] <;>
      nlinarith only [hsq']
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q,R,matrix,Matrix.mul_apply,Fin.sum_univ_two,det] <;> 
      field_simp [hn] <;> 
      nlinarith only [hsq',congrArg (fun x:ℝ=>A.a*x) hsq',congrArg (fun x:ℝ=>A.b*x) hsq',
        congrArg (fun x:ℝ=>A.c*x) hsq',congrArg (fun x:ℝ=>A.d*x) hsq']
  · exact div_pos (neg_pos.mpr hd) hs
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q,R,matrix,step,Matrix.mul_apply,Fin.sum_univ_two,det,tr] <;>
      field_simp [hn,ne_of_gt hr] <;> rw [hsq] <;> unfold rowSq <;> ring

#print axioms factor
end
end QRRecovery
