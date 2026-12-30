import PlaneSparse
/-! Extract an independent simple cycle-space basis. The cycle space is
realized on the dual of binary pair labels as the annihilator of all
vertex gradients. The nonedge coordinates vanish automatically. -/
namespace Gilbert.PlaneBasis
open Gilbert.PlaneParity SimpleGraph Module
open scoped Classical
variable {V : Type} {G : SimpleGraph V}

def CycleSpace (G : SimpleGraph V) : Submodule Bit (Dual Bit (Lab V)) where
  carrier := {f | ∀ w, Gradient G w → f w = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b p q w g
    exact (show (a+b) w = a w+b w from rfl).trans (by rw [p w g,q w g,add_zero])
  smul_mem' := by
    intro x f h w g
    change x • f w = 0
    rw [h w g,smul_zero]

def SimpleBasis (G : SimpleGraph V) :=
  ∃ b : Set (Dual Bit (Lab V)), LinearIndependent Bit (Subtype.val : b → Dual Bit (Lab V)) ∧
    Submodule.span Bit b = CycleSpace G ∧
    ∀ e, ∀ u ∈ b, ∀ v ∈ b, ∀ w ∈ b, u (PlaneParity.single e) ≠ 0 →
      v (PlaneParity.single e) ≠ 0 → w (PlaneParity.single e) ≠ 0 → u=v ∨ u=w ∨ v=w

lemma nonedge {f : Dual Bit (Lab V)} (h : f ∈ CycleSpace G) {e : Sym2 V}
    (a : e ∉ G.edgeSet) : f (PlaneParity.single e) = 0 := by
  apply h
  refine ⟨fun _ => 0,?_⟩
  intro x y g
  have k : s(x,y) ≠ e := by intro r; exact a (r ▸ (show s(x,y) ∈ G.edgeSet from g))
  simp [PlaneParity.single,k]

variable {I : Type} {t : Lab V → I → Bit} (a : Certificate G t)

noncomputable def row (a : Certificate G t) (i : I) : Dual Bit (Lab V) where
  toFun w := t w i
  map_add' w v := a.1 w v i
  map_smul' x w := by
    have z : t 0 i = 0 := (a.2.1 0).mpr ⟨fun _ => 0,by simp⟩ i
    have e : ∀ b : Bit, b=0 ∨ b=1 := by decide +kernel
    rcases e x with rfl|rfl <;> simp [z]

lemma span_eq [Fintype V] (a : Certificate G t) :
    Submodule.span Bit (Set.range (row a)) = CycleSpace G := by
  let W := Submodule.span Bit (Set.range (row a))
  have k (w : Lab V) : w ∈ W.dualCoannihilator ↔ Gradient G w := by
    change w ∈ (↑(Submodule.span Bit (Set.range (row a))).dualCoannihilator : Set (Lab V)) ↔ _
    rw [Submodule.coe_dualCoannihilator_span,← a.2.1 w]
    simp only [Set.mem_setOf,Set.forall_mem_range]
    rfl
  change W = _
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W)]
  apply SetLike.ext
  intro f
  rw [Submodule.mem_dualAnnihilator]
  simp only [k]; rfl

theorem basis [Fintype V] (a : Certificate G t) : SimpleBasis G := by
  obtain ⟨b,s,h,i⟩ := exists_linearIndependent Bit (Set.range (row a))
  refine ⟨b,i,h.trans (span_eq a),?_⟩
  intro e x u y v z w
  obtain ⟨p,rfl⟩ := s u
  obtain ⟨q,rfl⟩ := s v
  obtain ⟨r,rfl⟩ := s w
  intro l m n
  rcases a.2.2 e p q r l m n with g|g|g
  · exact Or.inl (congrArg _ g)
  · exact Or.inr (Or.inl (congrArg _ g))
  · exact Or.inr (Or.inr (congrArg _ g))

theorem planar_reduction [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    {C : Type} {L : SixSite.Layout G} (P : Frame L C) :
    SimpleBasis (SixGraph.graph L) ∧ Fintype.card (SixGraph.Y G) ≤ 13 * Fintype.card V ∧
    ∀ k io, GraphDecision.Repair (SixGraph.graph L) SixGraph.wt (G.edgeFinset.card+k) io ↔
      ∃ S, Bivalued.IsVC G S ∧ S.card ≤ k :=
  ⟨basis (PlaneSparse.certificate P),SixLayout.size G L,SixReduction.reduction L⟩

end Gilbert.PlaneBasis
#print axioms Gilbert.PlaneBasis.planar_reduction
