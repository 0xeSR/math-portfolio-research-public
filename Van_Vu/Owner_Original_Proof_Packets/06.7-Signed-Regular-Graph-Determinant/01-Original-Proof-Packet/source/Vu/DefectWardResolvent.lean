import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/- Exact finite resolvent and Ward contractions in the regular graph
transport. The inverse equations, which actual off-real resolvents
satisfy, are explicit. No spectral limiting estimate is assumed. -/
namespace Vu.DefectWardResolvent
open Matrix
open scoped Matrix BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem left_action (A K : Matrix V V ℂ) (z : ℂ)
    (h : (A-z • (1:Matrix V V ℂ))*K=1) : A*K=1+z•K := by
  rw [sub_mul,Matrix.smul_mul,one_mul] at h
  exact eq_add_of_sub_eq h

theorem right_action (A K : Matrix V V ℂ) (z : ℂ)
    (h : K*(A-z • (1:Matrix V V ℂ))=1) : K*A=1+z•K := by
  rw [mul_sub,Matrix.mul_smul,mul_one] at h
  exact eq_add_of_sub_eq h

theorem resolvent_difference (A K L : Matrix V V ℂ) (z v : ℂ)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hL : (A-v • (1:Matrix V V ℂ))*L=1) :
    K-L=(z-v)•(K*L) := by
  have hh₁ : K*(A-v • (1:Matrix V V ℂ))*L=K := by
    rw [Matrix.mul_assoc,hL,mul_one]
  have hh₂ : K*(A-z • (1:Matrix V V ℂ))*L=L := by
    rw [hK,one_mul]
  have he : (A-v • (1:Matrix V V ℂ))-(A-z • (1:Matrix V V ℂ)) =
      (z-v)•(1:Matrix V V ℂ) := by
    rw [sub_smul]
    abel
  calc
    K-L=K*((A-v • (1:Matrix V V ℂ))-(A-z • (1:Matrix V V ℂ)))*L := by
      rw [mul_sub,sub_mul,hh₁,hh₂]
    _ = _ := by rw [he,Matrix.mul_smul,mul_one,Matrix.smul_mul]

theorem ward_trace (A K : Matrix V V ℂ) (z : ℂ) (hz : 0<z.im)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hL : (A-star z • (1:Matrix V V ℂ))*Kᴴ=1) :
    (trace (K*Kᴴ)).re=(trace K).im/z.im := by
  have h := congrArg trace (resolvent_difference A K Kᴴ z (star z) hK hL)
  rw [trace_sub,trace_conjTranspose,trace_smul] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def,Complex.sub_im,Complex.conj_im,
    smul_eq_mul,Complex.mul_im,Complex.sub_re,Complex.conj_re,sub_self,zero_mul,
    zero_add] at hi
  apply (eq_div_iff hz.ne').2
  nlinarith

theorem nonconjugated_first (A K : Matrix V V ℂ) (z : ℂ)
    (h : (A-z • (1:Matrix V V ℂ))*K=1) :
    A*(K*K)=K+z•(K*K) := by
  rw [← Matrix.mul_assoc,left_action A K z h,add_mul,one_mul,Matrix.smul_mul]

theorem nonconjugated_second (A K : Matrix V V ℂ) (z : ℂ)
    (h : (A-z • (1:Matrix V V ℂ))*K=1) :
    A*(A*(K*K))=1+(2*z)•K+(z*z)•(K*K) := by
  rw [nonconjugated_first A K z h,mul_add,Matrix.mul_smul,
    left_action A K z h,nonconjugated_first A K z h,smul_add,smul_smul]
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The actual conjugated product with one adjacency insertion equals
the Hermitian real part, expressed without division. -/
theorem conjugated_first (A K L : Matrix V V ℂ) (z : ℂ)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hA : (A-z • (1:Matrix V V ℂ))*K=1)
    (hL : (A-(-z) • (1:Matrix V V ℂ))*L=1) :
    (2:ℂ)•(A*(K*L))=K+L := by
  have hD := resolvent_difference A K L z (-z) hK hL
  rw [sub_neg_eq_add] at hD
  rw [← Matrix.mul_assoc,left_action A K z hA,add_mul,one_mul,
    Matrix.smul_mul,smul_add,smul_smul,two_mul,← hD]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem conjugated_second (A K L : Matrix V V ℂ) (z : ℂ)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hA : (A-z • (1:Matrix V V ℂ))*K=1)
    (hL : (A-(-z) • (1:Matrix V V ℂ))*L=1) :
    A*(A*(K*L))=1+(z*z)•(K*L) := by
  have hD := resolvent_difference A K L z (-z) hK hL
  rw [sub_neg_eq_add] at hD
  have hF := conjugated_first A K L z hK hA hL
  have hA2 := congrArg (fun X : Matrix V V ℂ => A*X) hF
  change A*((2:ℂ)•(A*(K*L))) = A*(K+L) at hA2
  rw [Matrix.mul_smul,mul_add,left_action A K z hA,left_action A L (-z) hL] at hA2
  have hE : (1+z•K)+(1+(-z)•L) =
      (2:ℂ)•(1+(z*z)•(K*L)) := by
    ext a b
    have he := congrArg (fun M : Matrix V V ℂ => M a b) hD
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination z*he
  have hh := hA2.trans hE
  ext a b
  have he := congrArg (fun M : Matrix V V ℂ => M a b) hh
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) he

omit [DecidableEq V] in
theorem frobenius_trace (K : Matrix V V ℂ) :
    (trace (K*Kᴴ)).re = ∑ a, ∑ b, Complex.normSq (K a b) := by
  unfold trace
  simp [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_re,Complex.normSq_apply,mul_neg]

theorem nonconjugated_first_trace (A K : Matrix V V ℂ) (z : ℂ)
    (h : (A-z • (1:Matrix V V ℂ))*K=1) :
    trace (A*(K*K))=trace K+z*trace (K*K) := by
  rw [nonconjugated_first A K z h,trace_add,trace_smul]
  rfl

theorem nonconjugated_second_trace (A K : Matrix V V ℂ) (z : ℂ)
    (h : (A-z • (1:Matrix V V ℂ))*K=1) :
    trace (A*(A*(K*K)))= (Fintype.card V:ℂ)+(2*z)*trace K+(z*z)*trace (K*K) := by
  rw [nonconjugated_second A K z h,trace_add,trace_add,trace_smul,trace_smul]
  simp

theorem conjugated_first_real_trace (A K : Matrix V V ℂ) (z : ℂ)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hA : (A-z • (1:Matrix V V ℂ))*K=1)
    (hL : (A-(-z) • (1:Matrix V V ℂ))*Kᴴ=1) :
    (trace (A*(K*Kᴴ))).re=(trace K).re := by
  have h := congrArg trace (conjugated_first A K Kᴴ z hK hA hL)
  simp only [trace_smul,trace_add,trace_conjTranspose,smul_eq_mul] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.mul_re,Complex.add_re,Complex.star_def] at hr
  linarith

theorem conjugated_second_real_trace (A K : Matrix V V ℂ) (z : ℂ)
    (hz : z.re=0)
    (hK : K*(A-z • (1:Matrix V V ℂ))=1)
    (hA : (A-z • (1:Matrix V V ℂ))*K=1)
    (hL : (A-(-z) • (1:Matrix V V ℂ))*Kᴴ=1) :
    (trace (A*(A*(K*Kᴴ)))).re =
      (Fintype.card V:ℝ) - z.im^2*(trace (K*Kᴴ)).re := by
  rw [conjugated_second A K Kᴴ z hK hA hL,trace_add,trace_smul]
  simp [Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.mul_im,hz,pow_two]
  ring

/-- Hermitian adjacency makes the conjugated resolvent the inverse at
the conjugate spectral parameter. -/
theorem conjugate_inverse (A K : Matrix V V ℂ) (z : ℂ)
    (hA : Aᴴ=A) (hK : K*(A-z • (1:Matrix V V ℂ))=1) :
    (A-star z • (1:Matrix V V ℂ))*Kᴴ=1 := by
  have h := congrArg Matrix.conjTranspose hK
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hA] using h

theorem ward_selfadjoint (A K : Matrix V V ℂ) (z : ℂ) (hz : 0<z.im)
    (hA : Aᴴ=A) (hK : K*(A-z • (1:Matrix V V ℂ))=1) :
    (trace (K*Kᴴ)).re=(trace K).im/z.im :=
  ward_trace A K z hz hK (conjugate_inverse A K z hA hK)

#print axioms resolvent_difference
#print axioms ward_trace
#print axioms nonconjugated_first
#print axioms nonconjugated_second
#print axioms conjugated_first
#print axioms conjugated_second
#print axioms frobenius_trace
#print axioms nonconjugated_first_trace
#print axioms nonconjugated_second_trace
#print axioms conjugated_first_real_trace
#print axioms conjugated_second_real_trace
#print axioms conjugate_inverse
#print axioms ward_selfadjoint
end
end Vu.DefectWardResolvent
