import PositiveSource
import Mathlib.Algebra.Polynomial.Identities
open Finset Polynomial
namespace RankTwo
noncomputable section
/-- Material polynomial represented by the source's normalized coefficients. -/
def arrPoly (d:ℕ)(a:A) : ℝ[X] :=
  ∑ j∈range (d+1), Polynomial.C ((-1:ℝ)^j*(d.choose j:ℝ)*a j)*X^(d-j)

theorem eval_arrPoly (d:ℕ)(a:A)(x:ℝ) : (arrPoly d a).eval x=fromCoeffs d a x := by
  simp only [arrPoly,fromCoeffs,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

theorem coeff_arrPoly (d:ℕ)(a:A)(j:ℕ)(hj:j≤d):
    (arrPoly d a).coeff (d-j)=(-1:ℝ)^j*(d.choose j:ℝ)*a j := by
  unfold arrPoly
  rw [finset_sum_coeff,sum_eq_single j]
  · simp only [coeff_C_mul,coeff_X_pow,ite_true,mul_one,if_pos rfl]
  · intro i hi hij
    have hi' := mem_range.mp hi
    have hne : d-i≠d-j := by omega
    simp only [coeff_C_mul,coeff_X_pow,if_neg hne,if_neg hne.symm,mul_zero]
  · intro h; exact False.elim (h (mem_range.mpr (by omega)))

theorem arr_degree (d:ℕ)(a:A)(h:a 0=1): (arrPoly d a).natDegree=d := by
  have hl : (arrPoly d a).natDegree≤d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
    simp only [arrPoly,finset_sum_coeff];apply sum_eq_zero;intro i _
    have hn : d-i≠j := by omega
    simp only [coeff_C_mul,coeff_X_pow,if_neg hn,if_neg hn.symm,mul_zero]
  apply le_antisymm hl
  apply le_natDegree_of_ne_zero
  simpa [h] using (show (arrPoly d a).coeff (d-0)≠0 by rw [coeff_arrPoly _ _ 0 (Nat.zero_le _)];simp [h])
theorem arr_monic (d:ℕ)(a:A)(h:a 0=1):(arrPoly d a).Monic := by
  change (arrPoly d a).coeff (arrPoly d a).natDegree=1
  rw [arr_degree d a h]
  simpa [h] using coeff_arrPoly d a 0 (Nat.zero_le _)

def tailZero (d:ℕ)(a:A):=∀n,d<n→a n=0

lemma rooted_tail {k:ℕ}(r:Fin (k+2)→ℝ):tailZero (k+2) (rooted r) := by
  intro n hn
  rcases n with _|(_|(_|j))
  · omega
  · omega
  · omega
  · simp [rooted,Nat.choose_eq_zero_of_lt hn]

theorem pos_tail {k:ℕ}{a:A}(ha:Pos k a):tailZero (k+2) a := by
  cases ha with
  | roots r hr => exact rooted_tail r
  | two p _ _ _ =>
    intro n hn
    rcases n with _|(_|(_|j)) <;> first | omega | rfl

theorem arr_injective {d:ℕ}{a b:A}(ha:tailZero d a)(hb:tailZero d b)
    (h:arrPoly d a=arrPoly d b): a=b := by
  funext j
  by_cases hj:j≤d
  · have hcoeff := congrArg (fun p:ℝ[X]=>p.coeff (d-j)) h
    change (arrPoly d a).coeff (d-j)=(arrPoly d b).coeff (d-j) at hcoeff
    rw [coeff_arrPoly _ _ _ hj,coeff_arrPoly _ _ _ hj] at hcoeff
    have nz : (-1:ℝ)^j*(d.choose j:ℝ)≠0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos hj).ne')
    exact mul_left_cancel₀ nz hcoeff
  · rw [ha j (by omega),hb j (by omega)]

theorem pos_as_list {k:ℕ}{a:A}(ha:Pos k a):
  ∃r:Fin (k+2)→ℝ,(∀i,0≤r i)∧a=rooted r := by
  obtain ⟨r,hr,hf,_⟩ := pos_repr ha
  refine ⟨r,hr,arr_injective (pos_tail ha) (rooted_tail r) ?_⟩
  apply Polynomial.funext
  intro z
  rw [eval_arrPoly,eval_arrPoly,rooted_as_product]
  exact hf z

#print axioms pos_as_list
#print axioms arr_monic
end
end RankTwo
