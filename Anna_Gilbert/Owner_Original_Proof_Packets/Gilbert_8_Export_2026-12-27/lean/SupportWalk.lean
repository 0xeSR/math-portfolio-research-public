import MetricBridge
/-! A support criterion directly from walk consistency, including positive
lengths and the increase-only variant. Uses a uniform positive floor a. -/
namespace Gilbert.SupportWalk
open Gilbert.Cut Gilbert.Glue Gilbert.MetricBridge SimpleGraph Finset
variable {V : Type*}

theorem envelope (G : SimpleGraph V) (w : Sym2 V → ℝ) [Fintype V] (hw : ∀ e, 0 ≤ w e) (ok : Consistent G w) :
    ∃ d : V → V → ℝ, PM univ d ∧ (∀ x y, G.Adj x y → d x y = w s(x,y)) ∧
      (∀ x y, (∀ p : G.Walk x y, w s(x,y) ≤ walkWeight w p) → w s(x,y) ≤ d x y) := by
  classical
  let L := ∑ e : Sym2 V, w e
  have nonneg : 0 ≤ L := sum_nonneg fun i _ => hw i
  have top : ∀ e, w e ≤ L := fun e => single_le_sum (fun i _ => hw i) (mem_univ e)
  let d := fun x y => sInf (lengths G w L x y)
  have low : ∀ x y t, t ∈ lengths G w L x y → 0 ≤ t := by
    rintro x y t (rfl|⟨p,rfl⟩)
    · exact nonneg
    · exact walk_nonneg G w hw p
  have lower : ∀ x y a, a ≤ L → (∀ p : G.Walk x y, a ≤ walkWeight w p) → a ≤ d x y := by
    intro x y a aL hp
    apply le_csInf (show (lengths G w L x y).Nonempty from ⟨L,Or.inl rfl⟩)
    rintro t (rfl|⟨p,rfl⟩)
    · exact aL
    · exact hp p
  have bound : ∀ x y, BddBelow (lengths G w L x y) := fun x y => ⟨0,low x y⟩
  have cap : ∀ x y, d x y ≤ L := fun x y => csInf_le (bound x y) (Or.inl rfl)
  have walks : ∀ {x y}, ∀ p : G.Walk x y, d x y ≤ walkWeight w p :=
    fun {x y} p => csInf_le (bound x y) (Or.inr ⟨p,rfl⟩)
  have pos : ∀ x y, 0 ≤ d x y :=
    fun x y => lower x y 0 nonneg (fun p => walk_nonneg G w hw p)
  have rev : ∀ x y, d y x ≤ d x y := by
    intro x y
    apply lower x y _ (cap _ _)
    intro p
    simpa [walkWeight] using walks p.reverse
  refine ⟨d,⟨?_,?_,?_⟩,?_,fun x y h => lower x y _ (top _) h⟩
  · intro x _
    exact le_antisymm (by simpa [walkWeight] using walks (SimpleGraph.Walk.nil : G.Walk x x)) (pos _ _)
  · intro x _ y _
    exact le_antisymm (rev y x) (rev x y)
  · intro x _ y _ z _
    apply sub_le_iff_le_add.mp
    apply lower x y _ (by linarith [cap x z,pos y z])
    intro p
    have k : d x z - walkWeight w p ≤ d y z := by
      apply lower y z _ (by linarith [cap x z, walk_nonneg G w hw p])
      intro q
      have a : d x z ≤ walkWeight w p + walkWeight w q := by
        simpa [walkWeight] using walks (p.append q)
      linarith
    linarith
  · intro x y adj
    apply le_antisymm
    · simpa [walkWeight] using walks (SimpleGraph.Walk.cons adj .nil)
    · exact lower x y _ (top _) (ok x y adj)

variable {G : SimpleGraph V} {w : Sym2 V → ℝ} {S : Finset (Sym2 V)}

def On (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (io : Bool) :=
  ∃ l : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < l e) ∧ Consistent G l ∧
    (∀ e ∈ G.edgeSet, e ∉ S → l e = w e) ∧ (io = true → ∀ e ∈ G.edgeSet, w e ≤ l e)

def Tests (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) (io : Bool) :=
  ∀ x y, G.Adj x y → (io = true ∨ s(x,y) ∉ S) →
    ∀ p : (G.deleteEdges ↑S).Walk x y, w s(x,y) ≤ walkWeight w p

lemma needed {io : Bool} (h : On G w S io) : Tests G w S io := by
  obtain ⟨l,_,ok,f,inc⟩ := h
  have lift : ∀ {x y}, ∀ p : (G.deleteEdges ↑S).Walk x y,
      ∃ q : G.Walk x y, walkWeight l q = walkWeight w p := by
    intro x y p
    induction p with
    | nil => exact ⟨.nil,rfl⟩
    | @cons x y z e p ih =>
      obtain ⟨q,k⟩ := ih
      obtain ⟨a,b⟩ := deleteEdges_adj.mp e
      refine ⟨.cons a q,?_⟩
      simp only [walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons] at *
      rw [f _ a b,k]
  intro x y a c p
  obtain ⟨q,k⟩ := lift p
  rw [← k]
  apply le_trans _ (ok _ _ a q)
  exact c.elim (fun i => inc i _ a) (fun m => (f _ a m).ge)

theorem criterion [Fintype V] {io : Bool} {a : ℝ} (ha : 0 < a) (hw : ∀ e, a ≤ w e) :
    On G w S io ↔ Tests G w S io := by
  classical
  refine ⟨needed,?_⟩
  intro t
  have c : Consistent (G.deleteEdges ↑S) w := by
    intro x y e
    obtain ⟨h,l⟩ := deleteEdges_adj.mp e
    exact t _ _ h (.inr l)
  obtain ⟨d,pm,read,ge⟩ := envelope _ _ (fun e => ha.le.trans (hw e)) c
  let l : Sym2 V → ℝ := Sym2.lift ⟨d,fun x y => pm.symm x (mem_univ _) y (mem_univ _)⟩
  let r := fun e => max a (l e)
  have pos : ∀ e, 0 < r e := fun _ => ha.trans_le (le_max_left _ _)
  have dom : ∀ x y, G.Adj x y → ∀ p : G.Walk x y, a ≤ walkWeight r p := by
    intro x y h p
    cases p with
    | nil => exact (h.ne rfl).elim
    | cons e p =>
      have z := walk_nonneg G r (fun e => (pos e).le) p
      simp only [walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons] at *
      exact le_add_of_le_of_nonneg (le_max_left _ _) z
  have le : ∀ {x y}, ∀ p : G.Walk x y, d x y ≤ walkWeight r p := by
    intro x y p
    induction p with
    | nil => simp [pm.zero _ (mem_univ _),walkWeight]
    | @cons x y z e p ih =>
      have k := pm.tri x (mem_univ _) y (mem_univ _) z (mem_univ _)
      simp only [walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons] at *
      exact k.trans (add_le_add (le_max_right _ _) ih)
  refine ⟨r,fun e _ => pos e,fun x y h p => max_le (dom x y h p) (le p),?_,?_⟩
  · intro e h m
    induction e using Sym2.ind with
    | _ x y =>
      change max a (d x y) = _
      rw [read _ _ (deleteEdges_adj.mpr ⟨h,m⟩),max_eq_right (hw _)]
  · intro i e h
    induction e using Sym2.ind with
    | _ x y => exact (ge x y (t x y h (.inl i))).trans (le_max_right _ _)

end Gilbert.SupportWalk
#print axioms Gilbert.SupportWalk.criterion
