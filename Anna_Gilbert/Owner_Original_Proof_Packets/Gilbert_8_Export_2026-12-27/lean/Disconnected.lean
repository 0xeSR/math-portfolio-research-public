import MetricBridge
import GraphDecision

/-! Distance extension across disconnected components for the budget theorem. -/
namespace Gilbert.Disconnected
open Gilbert.GraphDecision Gilbert.SPExact Gilbert.MetricBridge Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {E : List (Edge V)} {w : Sym2 V → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma same_walk (l r : Sym2 V → ℝ) (h : ∀ e ∈ G.edgeSet, r e = l e)
    {x y : V} (p : G.Walk x y) : Cut.walkWeight r p = Cut.walkWeight l p := by
  induction p with
  | nil => rfl
  | @cons a b c e p ih =>
    simp only [Cut.walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons] at *
    rw [h _ e,ih]

theorem bridge (a : Input G w E) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e)
    (u v : V) (io : Bool) (c : ℕ) :
    Repair G w c io ↔ ∃ t, Feas univ E u v t c io := by
  constructor
  · rintro ⟨l,pos,cons,inc,sz⟩
    let r := fun e => max 0 (l e)
    have eq : ∀ e ∈ G.edgeSet, r e = l e := fun e h => max_eq_right (pos _ h).le
    have ok : Cut.Consistent G r := by
      intro x y h p
      rw [eq _ h,same_walk l r eq p]
      exact cons _ _ h p
    obtain ⟨d,pm,k⟩ := extension G r (fun _ => le_max_left _ _) ok
    have read : ∀ x y, G.Adj x y → l s(x,y) = d x y :=
      fun x y e => by rw [k x y e,eq _ e]
    refine ⟨d u v,d,pm,rfl,by rwa [cost_eq a d l read],?_⟩
    intro i e he
    have g := read_edge a e he
    rw [a.weight e he,← read _ _ g]
    exact inc i _ g
  · rintro ⟨_,d,pm,_,k,inc⟩
    let l := Sym2.lift ⟨d,fun x y => pm.symm x (mem_univ _) y (mem_univ _)⟩
    have read : ∀ x y, G.Adj x y → l s(x,y) = d x y := fun _ _ _ => rfl
    let r := fun e => max 1 (l e)
    have ok : Cut.Consistent G r := by
      apply restrict_pm G r _ (floor_metric _ d pm).1
      intro x y e
      rw [floorOne,if_neg e.ne]
      rfl
    refine ⟨r,fun _ _ => one_pos.trans_le (le_max_left _ _),ok,?_,?_⟩
    · intro h e he
      have m : e ∈ (E.map key).toFinset := by rw [a.list]; exact mem_edgeFinset.mpr he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      rw [← a.weight q hq]
      exact (inc h q hq).trans (le_max_right _ _)
    · rw [cost_eq a d l read] at k
      apply le_trans _ k
      apply card_le_card
      intro e he
      obtain ⟨m,ne⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨m,fun eq => ne ?_⟩
      unfold r
      rw [eq,max_eq_right (hw _ (mem_edgeFinset.mp m))]

end Gilbert.Disconnected
#print axioms Gilbert.Disconnected.bridge
