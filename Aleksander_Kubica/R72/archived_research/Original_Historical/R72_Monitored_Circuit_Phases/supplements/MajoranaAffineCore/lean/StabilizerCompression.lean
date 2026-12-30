import DarkRank
import Mathlib.Tactic.NoncommRing
namespace MajoranaAffine
noncomputable section

theorem anticommuting_compression_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P U W : V→ₗ[ℂ] V) (hleft : P*U=P) (hright : U*P=P)
    (hanti : U*W=-(W*U)) : P*W*P=0 := by
  have he : P*W*P=-(P*W*P) := by
    calc
      _ = (P*U)*W*P := by rw [hleft]
      _ = P*(U*W)*P := by noncomm_ring
      _ = -(P*W*(U*P)) := by rw [hanti];noncomm_ring
      _ = _ := by rw [hright]
  have ht : (2:ℂ) • (P*W*P)=0 := by
    rw [two_smul]
    calc
      _ = -(P*W*P)+(P*W*P) := congrArg (fun x=>x+(P*W*P)) he
      _ = 0 := neg_add_cancel _
  have hh := congrArg (fun Z : V→ₗ[ℂ]V=>(2:ℂ)⁻¹ • Z) ht
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0),smul_zero] using hh

theorem signed_stabilizer_compression {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P U W : V→ₗ[ℂ] V) (s : ℂ) (hs : s≠0)
    (hleft : P*U=s • P) (hright : U*P=s • P)
    (hanti : U*W=-(W*U)) : P*W*P=0 := by
  let S := s⁻¹ • U
  have hl : P*S=P := by dsimp [S];rw [mul_smul_comm,hleft,inv_smul_smul₀ hs]
  have hr : S*P=P := by dsimp [S];rw [smul_mul_assoc,hright,inv_smul_smul₀ hs]
  have ha : S*W=-(W*S) := by dsimp [S];rw [smul_mul_assoc,mul_smul_comm,hanti,smul_neg]
  exact anticommuting_compression_zero P S W hl hr ha

theorem stabilizer_word_scalar {R : Type*} [Ring R]
    (P : R) (w : List R) (h : ∀u∈w,P*u=P) (hP : P*P=P) : P*w.prod*P=P := by
  have hh : P*w.prod=P := by
    induction w with
    | nil => simp
    | cons u us ih =>
      rw [List.prod_cons,←mul_assoc,h u List.mem_cons_self]
      exact ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
  rw [hh,hP]

#print axioms anticommuting_compression_zero
#print axioms signed_stabilizer_compression
#print axioms stabilizer_word_scalar
end
end MajoranaAffine
