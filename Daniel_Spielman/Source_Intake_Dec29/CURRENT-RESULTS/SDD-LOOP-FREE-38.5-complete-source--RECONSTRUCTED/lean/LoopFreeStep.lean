import LoopFreeCore
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V]
def off (A:Matrix V V ℝ):Matrix V V ℝ:=fun i j=>if i=j then 0 else A i j
def rd (A:Matrix V V ℝ) (d:V→ℝ):V→ℝ:=fun i=>d i-A i i
lemma q_off (A:Matrix V V ℝ) (x:V→ℝ):q (off A) x=q A x-dq (fun i=>A i i) x:=by
  unfold q dq
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  have he (j:V):x i*off A i j*x j=x i*A i j*x j-(if j=i then A i i*(x i)^2 else 0):=by
    by_cases hj:j=i
    · subst j;simp [off];ring
    · simp [off,hj,Ne.symm hj]
  simp_rw [he,sum_sub_distrib]
  simp
lemma dq_rd (A:Matrix V V ℝ) (d x:V→ℝ):dq (rd A d) x=dq d x-dq (fun i=>A i i) x:=by
  simp [dq,rd,sub_mul,sum_sub_distrib]
lemma q_single (A:Matrix V V ℝ) (i:V):q A (fun j=>if j=i then 1 else 0)=A i i:=by
  classical
  unfold q
  rw [sum_eq_single i]
  · simp [ite_mul,mul_ite]
  · intro j _ hj;simp [hj]
  · simp
lemma dq_single (d:V→ℝ) (i:V):dq d (fun j=>if j=i then 1 else 0)=d i:=by
  classical
  simp [dq,ite_pow,mul_ite]
theorem remove_diagonal (A:Matrix V V ℝ) (d:V→ℝ) (α:ℝ)
    (hα:0≤α) (hα1:α<1) (hd:∀i,0<d i) (hs:symm A) (hA:∀i j,0≤A i j)
    (hu:upper A d α):
    pair (off A) (rd A d) α α:=by
  have hd':∀i,0<rd A d i:=by
    intro i
    have h:=hu (fun j=>if j=i then 1 else 0)
    rw [q_single,dq_single] at h
    unfold rd
    nlinarith [mul_pos (sub_pos.mpr hα1) (hd i)]
  have hoff:∀i j,0≤off A i j:=by intro i j;unfold off;split_ifs <;> simp [hA]
  have hsym:symm (off A):=by
    intro i j
    by_cases h:i=j
    · subst j;rfl
    · simp [off,h,Ne.symm h,hs i j]
  have hup:upper (off A) (rd A d) α:=by
    intro x
    rw [q_off,dq_rd]
    have hdiag:0≤dq (fun i => A i i) x:=sum_nonneg fun i _=>mul_nonneg (hA i i) (_root_.sq_nonneg _)
    have hh:=hu x
    nlinarith [mul_nonneg (show 0≤1-α by linarith) hdiag]
  exact ⟨hd',hoff,hsym,hup,fun x=>(neg_le_abs _).trans (upper_abs _ _ _ hoff hup x) |> fun h=>by linarith⟩
theorem zero_diagonal_square (A:Matrix V V ℝ) (d:V→ℝ) (α:ℝ)
    (ha:0<α) (ha1:α<1) (hd:∀i,0<d i) (hs:symm A) (hA:∀i j,0≤A i j)
    (hu:upper A d α):
    pair (off (sqA A d)) (rd (sqA A d) d) (α^2) (α^2) ∧
    (∀i,off (sqA A d) i i=0)∧
    (∀x,dq (rd (sqA A d) d) x-q (off (sqA A d)) x=dq d x-q (sqA A d) x):=by
  refine ⟨remove_diagonal _ _ _ (_root_.sq_nonneg α) (by nlinarith) hd
    (sq_symm A d hs) (LoopFree.sq_nonneg A d hd hA) (square_upper A d α ha hd hs hA hu),?_,?_⟩
  · intro i;simp [off]
  · intro x;rw [q_off,dq_rd];ring
end
end LoopFree
#print axioms LoopFree.remove_diagonal
#print axioms LoopFree.zero_diagonal_square
