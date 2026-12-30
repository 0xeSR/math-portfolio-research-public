import Mathlib
open Finset

namespace Gilbert.ProfileCount

/-- Finite output pairs only. Child coordinate sets may also include values
arising from disconnected child profiles. -/
abbrev P := ℝ × ℝ
def score (p : P) := p.1 + p.2

theorem series (a b : P) :
    score (a.1+b.1, max (a.2-b.1) (b.2-a.1)) = max (score a) (score b) := by
  simp only [score, add_max]
  congr 1 <;> ring

def Anti (F : Finset P) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p.1 ≤ q.1 → q.2 ≤ p.2 → p = q

theorem injective_score {F : Finset P} (h : Anti F) : Set.InjOn score ↑F := by
  intro p hp q hq he
  unfold score at he
  rcases le_total p.1 q.1 with hl | hl
  · exact h p hp q hq hl (by linarith)
  · exact (h q hq p hp hl (by linarith)).symm

/-- At a fixed cost, charge a non-inherited score to a distance or
a demand from the other child. -/
theorem charge {F : Finset P} (h : Anti F) (A D R : Finset ℝ)
    (src : ∀ p ∈ F, score p ∈ A ∨ p.1 ∈ D ∨ p.2 ∈ R) :
    ((F.image score) \ A).card ≤ D.card + R.card := by
  classical
  let X := F.filter (fun p => p.1 ∈ D)
  let Y := F.filter (fun p => p.2 ∈ R)
  have hx : X.card ≤ D.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => (mem_filter.mp hp).2
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).1
      have hq' := (mem_filter.mp hq).1
      rcases le_total q.2 p.2 with hl | hl
      · exact h p hp' q hq' he.le hl
      · exact (h q hq' p hp' he.ge hl).symm
  have hy : Y.card ≤ R.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun p hp => (mem_filter.mp hp).2
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).1
      have hq' := (mem_filter.mp hq).1
      rcases le_total p.1 q.1 with hl | hl
      · exact h p hp' q hq' hl he.ge
      · exact (h q hq' p hp' hl he.le).symm
  have hs : F.image score \ A ⊆ (X ∪ Y).image score := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    refine mem_image.mpr ⟨p, ?_, rfl⟩
    rcases (src p hp).resolve_left h2 with hd | hr
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hp,hd⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,hr⟩))
  exact (card_le_card hs).trans (card_image_le.trans
    ((card_union_le X Y).trans (Nat.add_le_add hx hy)))

end Gilbert.ProfileCount

#print axioms Gilbert.ProfileCount.series
#print axioms Gilbert.ProfileCount.injective_score
#print axioms Gilbert.ProfileCount.charge
