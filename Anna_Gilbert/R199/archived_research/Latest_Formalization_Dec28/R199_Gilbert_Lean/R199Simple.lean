import R199Physical
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Simple
open GilbertCliqueCut R199Physical
variable {I : Inst}

def SamePair (u v x y : V I) : Prop := (u=x ∧ v=y) ∨ (u=y ∧ v=x)

theorem samepair_symm {u v x y : V I} (h : SamePair u v x y) : SamePair x y u v := by
  rcases h with h|h
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr ⟨h.2.symm,h.1.symm⟩

theorem track_interior {e : HE I} {c : Fin (I.K+1)} {i : Nat}
    (h0 : 0<i) (hl : i<len e) : track e c i = V.inner e c i := by
  simp [track,show i≠0 by omega,show i≠len e by omega]

theorem hard_has_inner (e : HE I) (c : Fin (I.K+1)) (i : Nat) (hi : i<len e) :
    ∃ j, 0<j ∧ j<len e ∧ (esrc (E.hard e c i)=V.inner e c j ∨ edst (E.hard e c i)=V.inner e c j) := by
  have hlen := two_le_len e
  by_cases hz : i=0
  · subst i
    exact ⟨1,by omega,by omega,Or.inr (track_interior (by omega) (by omega))⟩
  · exact ⟨i,by omega,hi,Or.inl (track_interior (by omega) hi)⟩

theorem inner_track_unique {e e' : HE I} {c c' : Fin (I.K+1)} {i j : Nat}
    (h : track e' c' i = V.inner e c j) : e'=e ∧ c'=c ∧ i=j := by
  unfold track at h
  split at h
  · contradiction
  split at h
  · contradiction
  · cases h; exact ⟨rfl,rfl,rfl⟩

theorem track_injective (e : HE I) (c : Fin (I.K+1)) (i j : Nat)
    (hi : i≤len e) (hj : j≤len e) (h : track e c i=track e c j) :
    i=j := by
  have hl := two_le_len e
  have hsd : src e ≠ dst e := by
    cases e <;> simp [src,dst] <;> omega
  unfold track at h
  repeat' first | split at h | simp_all | omega

theorem hard_same_pair {e e' : HE I} {c c' : Fin (I.K+1)} {i i' : Nat}
    (hi : i<len e) (hi' : i'<len e')
    (h : SamePair (esrc (E.hard e c i)) (edst (E.hard e c i))
      (esrc (E.hard e' c' i')) (edst (E.hard e' c' i'))) :
    E.hard e c i = E.hard e' c' i' := by
  obtain ⟨j,hj0,hjl,hinner⟩ := hard_has_inner e c i hi
  have hec : e'=e ∧ c'=c := by
    rcases h with h|h <;> rcases hinner with hh|hh
    · have := inner_track_unique (h.1.symm.trans hh); exact ⟨this.1,this.2.1⟩
    · have := inner_track_unique (h.2.symm.trans hh); exact ⟨this.1,this.2.1⟩
    · have := inner_track_unique (h.1.symm.trans hh); exact ⟨this.1,this.2.1⟩
    · have := inner_track_unique (h.2.symm.trans hh); exact ⟨this.1,this.2.1⟩
  obtain ⟨hee,hcc⟩ := hec
  subst e'; subst c'
  rcases h with h|h
  · have he := track_injective e c i i' (by omega) (by omega) h.1
    subst i'; rfl
  · have h1 := track_injective e c i (i'+1) (by omega) (by omega) h.1
    have h2 := track_injective e c (i+1) i' (by omega) (by omega) h.2
    omega

theorem hard_no_soft_pair {e : HE I} {c : Fin (I.K+1)} {i : Nat}
    (hi : i<len e) (u v : Pt I) :
    ¬ SamePair (esrc (E.hard e c i)) (edst (E.hard e c i)) (V.main u) (V.main v) := by
  intro h
  obtain ⟨j,_,_,hj⟩ := hard_has_inner e c i hi
  rcases h with h|h <;> rcases hj with he|he
  · have hh := h.1.symm.trans he; cases hh
  · have hh := h.2.symm.trans he; cases hh
  · have hh := h.1.symm.trans he; cases hh
  · have hh := h.2.symm.trans he; cases hh

theorem edge_pair_injective (e f : E I) (he : valid e) (hf : valid f)
    (h : SamePair (esrc e) (edst e) (esrc f) (edst f)) : e=f := by
  cases e with
  | ce g i =>
    cases f with
    | ce g' i' =>
      rcases h with h|h <;> simp [esrc,edst] at h
      · obtain ⟨hg,hi⟩ := h; subst g'; subst i'; rfl
      · omega
    | xe u => simp [SamePair,esrc,edst] at h
    | hard a c j => exact False.elim (hard_no_soft_pair hf.2 _ _ (samepair_symm h))
  | xe u =>
    cases f with
    | ce g i => simp [SamePair,esrc,edst] at h
    | xe u' =>
      simp [SamePair,esrc,edst] at h
      subst u'; rfl
    | hard a c j => exact False.elim (hard_no_soft_pair hf.2 _ _ (samepair_symm h))
  | hard a c j =>
    cases f with
    | ce g i => exact False.elim (hard_no_soft_pair he.2 _ _ h)
    | xe u => exact False.elim (hard_no_soft_pair he.2 _ _ h)
    | hard b d k => exact hard_same_pair he.2 hf.2 h

#print axioms samepair_symm
#print axioms track_interior
#print axioms hard_has_inner
#print axioms inner_track_unique
#print axioms track_injective
#print axioms hard_same_pair
#print axioms hard_no_soft_pair
#print axioms edge_pair_injective
end R199Simple

