import SixReduction
namespace Gilbert.SixLayout
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixGraph Gilbert.GraphDecision
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

omit [LinearOrder V] in
lemma assign (m : H.maxDegree ≤ 3) : Nonempty (Layout H) := by
  have a (v : V) : Nonempty (H.neighborSet v ↪ Slot) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [card_neighborSet_eq_degree,Fintype.card_fin]
    exact (H.degree_le_maxDegree v).trans m
  let g := fun v => (a v).some
  refine ⟨⟨fun d => g d.fst ⟨d.snd,d.adj⟩,?_⟩⟩
  rintro ⟨⟨v,w⟩,p⟩ ⟨⟨u,z⟩,q⟩
  change v = u → g v ⟨w,p⟩ = g u ⟨z,q⟩ → _
  intro e; subst u
  intro h
  have t : w = z := congrArg Subtype.val ((g v).injective h)
  subst z
  rfl

omit [LinearOrder V] in
lemma size (L : Layout H) : Fintype.card (Y H) ≤ 13 * Fintype.card V := by
  have k : Function.Injective (fun d : H.Dart => (d.fst,L.slot d)) := by
    intro d e h
    exact L.inj d e (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have c := Fintype.card_le_of_injective _ k
  simp only [Fintype.card_prod,Fintype.card_fin,Slot] at c
  simp only [Y,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,X,Fintype.card_fin]
  omega

theorem subcubic (m : H.maxDegree ≤ 3) :
    ∃ L : Layout H, Fintype.card (Y H) ≤ 13 * Fintype.card V ∧
      (∀ e : Sym2 (Y H), wt e = 1 ∨ wt e = 6) ∧
      ∀ k io, Repair (graph L) wt (H.edgeFinset.card+k) io ↔
        ∃ C, IsVC H C ∧ C.card ≤ k := by
  obtain ⟨L⟩ := assign H m
  exact ⟨L,size H L,values,SixReduction.reduction L⟩

end Gilbert.SixLayout
#print axioms Gilbert.SixLayout.subcubic
