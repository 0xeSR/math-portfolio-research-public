import FiniteReduction
/-! Encoding every vertex of the finite target in a polynomial-size type. -/
namespace Gilbert.ReductionSize
open Gilbert.Network Gilbert.FiniteReduction Gilbert.CliqueCut
variable (I : Inst)

abbrev Code := (Bool ⊕ I.U ⊕ (I.Gad × Fin (2*I.m+2)) ⊕
    (ECode I × Fin (I.K+1) × Fin I.ell)) ⊕ (Fin (I.K+1) × Bool)

lemma length_bound (e : HE I) : len e ≤ I.ell := by
  cases e <;> simp only [len,Inst.ell] <;> omega

def tag : Core I → (Bool ⊕ I.U ⊕ (I.Gad × Fin (2*I.m+2)) ⊕
    (ECode I × Fin (I.K+1) × Fin I.ell))
  | ⟨.inl .S,_⟩ => .inl false
  | ⟨.inl .T,_⟩ => .inl true
  | ⟨.inl (.x u),_⟩ => .inr (.inl u)
  | ⟨.inl (.c g i),h⟩ => .inr (.inr (.inl (g,⟨i,Nat.lt_succ_of_le h⟩)))
  | ⟨.inr (e,j,i),h⟩ =>
      .inr (.inr (.inr (edgeCode I e,j,⟨i,lt_of_lt_of_le h (length_bound I e)⟩)))

lemma tag_injective : Function.Injective (tag I) := by
  rintro ⟨((_ | _ | _ | _) | ⟨e,j,i⟩),_⟩ ⟨((_ | _ | _ | _) | ⟨f,k,l⟩),_⟩ h <;>
    simp [tag,(edgeCode_inj I).eq_iff] at h ⊢ <;> exact h

theorem vertex_count [Fintype I.U] :
    let g := Fintype.card I.Gad
    Nat.card (Target I) ≤ 2 + (Fintype.card I.U + (g * (2*I.m+2) +
      g * (6 * (I.m+1)) * ((I.K+1) * I.ell))) + (I.K+1)*2 := by
  classical
  letI : Finite (Core I) := (finite_active I).to_subtype
  letI : Fintype (Core I) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective (tag I) (tag_injective I)
  rw [Nat.card_eq_fintype_card]
  unfold Target Cut.Vtx
  rw [Fintype.card_sum]
  simp only [ECode,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h ⊢
  exact Nat.add_le_add_right h _

end Gilbert.ReductionSize
#print axioms Gilbert.ReductionSize.vertex_count
