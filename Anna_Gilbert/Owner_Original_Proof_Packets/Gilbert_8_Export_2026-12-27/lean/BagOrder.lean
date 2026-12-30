import WidthTwo

/-! Tree decompositions as bags in parent-before-child order. A bag's
intersection with the union of earlier bags lies in one earlier bag,
or is empty. This allows redundant bags and multiple introductions. -/
namespace Gilbert.BagOrder
open Finset Gilbert.WidthTwo

variable {V : Type*} [DecidableEq V]

def vertices (L : Finset (Finset V)) := L.biUnion id
def pairs (K : Finset V) := K.offDiag.image (fun p => s(p.1,p.2))
def edges (L : Finset (Finset V)) := L.biUnion pairs

inductive Ordered : Finset (Finset V) → Prop where
  | empty : Ordered ∅
  | next {L : Finset (Finset V)} (prior : Ordered L) (K : Finset V)
      (size : K.card ≤ 3)
      (parent : K ∩ vertices L = ∅ ∨ ∃ P ∈ L, K ∩ vertices L ⊆ P) :
      Ordered (insert K L)

variable {S K : Finset V} {A B : Finset (Sym2 V)}

lemma pair_iff {e : Sym2 V} :
    e ∈ pairs K ↔ ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ e = s(x,y) := by
  simp only [pairs,mem_image,mem_offDiag]
  constructor
  · rintro ⟨⟨x,y⟩,⟨a,b,c⟩,rfl⟩
    exact ⟨x,a,y,b,c,rfl⟩
  · rintro ⟨x,a,y,b,c,rfl⟩
    exact ⟨(x,y),⟨a,b,c⟩,rfl⟩

lemma weaken (t : Elim S A) (sub : B ⊆ A) : Elim S B := by
  cases t with
  | base ne h => exact .base ne (sub.trans h)
  | step p f s l c e => exact .step p f s l c (fun x hx => e x (sub hx))

def Possible (S : Finset V) (A : Finset (Sym2 V)) :=
  (S.card < 2 ∧ A = ∅) ∨ Elim S A

lemma small (s : S.card ≤ 2) (sub : A ⊆ pairs S) : Possible S A := by
  by_cases h : S.card = 2
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
    refine Or.inr (.base ne ?_)
    intro e he
    obtain ⟨a,p,b,q,d,rfl⟩ := pair_iff.mp (sub he)
    simp only [mem_insert,mem_singleton] at p q
    rw [mem_singleton,Sym2.eq_iff]
    grind
  · left
    refine ⟨by omega,eq_empty_of_forall_notMem ?_⟩
    intro e he
    obtain ⟨a,p,b,q,d,_⟩ := pair_iff.mp (sub he)
    have t := card_le_card (show ({a,b} : Finset V) ⊆ S from insert_subset p (singleton_subset_iff.mpr q))
    simp [d] at t
    omega

lemma attach (t : Possible S A) (size : K.card ≤ 3)
    (parent : pairs (K ∩ S) ⊆ A) : Possible (K ∪ S) (pairs K ∪ A) := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases sub : K ⊆ S
    · rw [inter_eq_left.mpr sub] at parent
      rwa [union_eq_right.mpr sub,union_eq_right.mpr parent]
    obtain ⟨z,hz,fresh⟩ := not_subset.mp sub
    let N := K.erase z
    have sz : N.card ≤ 2 := by
      unfold N; rw [card_erase_of_mem hz]; omega
    have nested : pairs (N ∩ S) ⊆ A := by
      apply Subset.trans _ parent
      intro e he
      obtain ⟨a,p,b,q,d,rfl⟩ := pair_iff.mp he
      have l : N ∩ S ⊆ K ∩ S := inter_subset_inter (erase_subset _ _) Subset.rfl
      exact pair_iff.mpr ⟨a,l p,b,l q,d,rfl⟩
    have old : Possible (N ∪ S) (pairs N ∪ A) :=
      ih N (erase_ssubset hz) (by omega) nested
    have f : z ∉ N ∪ S := by simp [N,fresh]
    have eq : K ∪ S = insert z (N ∪ S) := by rw [← insert_union,show insert z N = K from insert_erase hz]
    rw [eq]
    rcases old with ⟨l,r⟩|o
    · have az : A = ∅ := (union_eq_empty.mp r).2
      rw [az,union_empty]
      apply small (by rw [card_insert_of_notMem f]; omega)
      intro e he
      have c : K ⊆ insert z (N ∪ S) := by rw [← eq]; exact subset_union_left
      obtain ⟨a,p,b,q,d,rfl⟩ := pair_iff.mp he
      exact pair_iff.mpr ⟨a,c p,b,c q,d,rfl⟩
    · right
      refine .step o f (N:=N) subset_union_left sz ?_ ?_
      · intro a p b q d
        exact mem_union_left _ (pair_iff.mpr ⟨a,p,b,q,d,rfl⟩)
      · intro e he
        rcases mem_union.mp he with k|k
        · obtain ⟨a,p,b,q,d,rfl⟩ := pair_iff.mp k
          by_cases x : a = z
          · subst a
            exact Or.inr ⟨b,mem_erase.mpr ⟨d.symm,q⟩,Sym2.eq_swap⟩
          by_cases y : b = z
          · subst b; exact Or.inr ⟨a,mem_erase.mpr ⟨x,p⟩,rfl⟩
          exact Or.inl (mem_union_left _ (pair_iff.mpr
            ⟨a,mem_erase.mpr ⟨x,p⟩,b,mem_erase.mpr ⟨y,q⟩,d,rfl⟩))
        · exact Or.inl (mem_union_right _ k)

theorem eliminate {L : Finset (Finset V)} (bags : Ordered L) :
    Possible (vertices L) (edges L) := by
  induction bags with
  | empty => left; simp [vertices,edges]
  | @next L _ K size parent ih =>
    rw [show vertices (insert K L) = K ∪ vertices L by simp [vertices],
      show edges (insert K L) = pairs K ∪ edges L by simp [edges]]
    apply attach ih size
    intro e he
    obtain ⟨a,p,b,q,d,rfl⟩ := pair_iff.mp he
    rcases parent with h|⟨P,m,l⟩
    · simp [h] at p
    · exact mem_biUnion.mpr ⟨P,m,pair_iff.mpr ⟨a,l p,b,l q,d,rfl⟩⟩

end Gilbert.BagOrder
#print axioms Gilbert.BagOrder.eliminate
