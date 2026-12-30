import SixLocal
import SixStrip
import SixLower
import SixPotential
/-! Direct logical reduction on the actual two-weight graph, including
arbitrary repaired real lengths and support normalization. -/
namespace Gilbert.SixReduction
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixGraph Gilbert.SixTags
open Gilbert.SixLower Gilbert.GraphDecision SimpleGraph Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]

theorem reduction (L : Layout H) (k : ℕ) (io : Bool) :
    Repair (graph L) wt (H.edgeFinset.card+k) io ↔ ∃ C, IsVC H C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨l,pos,ok,_,sz⟩
    let S := (graph L).edgeFinset.filter (fun e => l e ≠ wt e)
    let Z := S.image (tag L)
    let r := fun e => max 0 (l e)
    have eq : ∀ e ∈ (graph L).edgeSet, r e = l e := fun e m => max_eq_right (pos e m).le
    have cr : Gilbert.Cut.Consistent (graph L) r := by
      intro a b g p
      rw [eq _ g,Gilbert.Disconnected.same_walk l r eq p]
      exact ok _ _ g p
    obtain ⟨d,t,z⟩ := Gilbert.MetricBridge.extension _ r (fun _ => le_max_left _ _) cr
    have kept : Keeps L Z d := by
      intro a b m h
      have g : (graph L).Adj a b := Or.inl m
      rw [z a b g,eq _ g]
      by_contra diff
      exact h (mem_image_of_mem (tag L) (show s(a,b) ∈ S from
        mem_filter.mpr ⟨mem_edgeFinset.mpr g,diff⟩))
    obtain ⟨C,h,b⟩ := cover_of_ports H Z.toLeft
    have q := card_le_card (local_charge t kept)
    have u := card_le_card (strip_charge t kept)
    have w : Z.toLeft.card + Z.toRight.toLeft.card + Z.toRight.toRight.card ≤
        H.edgeFinset.card+k := (SixTags.count L S).trans sz
    exact ⟨C,h,by omega⟩
  · rintro ⟨C,a,b⟩
    obtain ⟨P,h,l,m⟩ := ports_of_cover H C a
    obtain ⟨r,p,c,g,i⟩ := SixPotential.on_graph (SixLocal.internal L P)
      (SixStrip.spanning L P h _) io
    refine ⟨r,p,c,i,le_trans (card_le_card ?_) ((cardinality L P (unpaid H P)).trans
      (Nat.add_le_add l (m.trans b)))⟩
    intro e z
    obtain ⟨y,t⟩ := mem_filter.mp z
    exact Classical.byContradiction fun v => t (g e (mem_edgeFinset.mp y) v)

end Gilbert.SixReduction
#print axioms Gilbert.SixReduction.reduction
