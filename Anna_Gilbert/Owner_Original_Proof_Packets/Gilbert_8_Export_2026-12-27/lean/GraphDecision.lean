import SPComplete
import MRPseudo

/-! Q3. A finite simple graph with weights ≥ 1, supplied with a valid
two-terminal decomposition. The root-table test decides the positive
walk-consistent repair problem and counts each graph edge once. -/
namespace Gilbert.GraphDecision
open Gilbert.MRPseudo Gilbert.SPExact Gilbert.SPComplete Gilbert.Glue Gilbert.Network
open Gilbert.TableWork Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {E : List (Edge V)} {w : Sym2 V → ℝ}

def key (e : Edge V) := s(e.a,e.b)
structure Input (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (E : List (Edge V)) : Prop where
  list : (E.map key).toFinset = G.edgeFinset
  distinct : (E.map key).Nodup
  weight : ∀ e ∈ E, e.w = w (key e)

lemma read_edge (a : Input G w E) (e : Edge V) (he : e ∈ E) : G.Adj e.a e.b := by
  have h : key e ∈ G.edgeFinset := by
    rw [← a.list,List.mem_toFinset]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact mem_edgeFinset.mp h

lemma cost_eq (a : Input G w E) (d : V → V → ℝ) (l : Sym2 V → ℝ)
    (read : ∀ x y, G.Adj x y → l s(x,y) = d x y) :
    cost d E = (G.edgeFinset.filter fun e => l e ≠ w e).card := by
  let p := fun e => decide (l e ≠ w e)
  have same : ((E.map key).filter p).toFinset = G.edgeFinset.filter (fun e => l e ≠ w e) := by
    rw [← a.list]
    ext e
    simp [p]
  rw [← same,List.toFinset_card_of_nodup (a.distinct.filter p),List.filter_map,List.length_map]
  unfold cost
  congr 1
  apply List.filter_congr
  intro e he
  have r : l (key e) = d e.a e.b := read _ _ (read_edge a e he)
  simp [p,r,a.weight e he]

def Repair (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (c : ℕ) (io : Bool) :=
  ∃ l : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < l e) ∧ Consistent G l ∧
    (io = true → ∀ e ∈ G.edgeSet, w e ≤ l e) ∧ (G.edgeFinset.filter fun e => l e ≠ w e).card ≤ c

theorem bridge (a : Input G w E) (con : G.Connected) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e)
    (u v : V) (io : Bool) (c : ℕ) :
    Repair G w c io ↔ ∃ t, Feas univ E u v t c io := by
  unfold Repair
  rw [mr_iff_pm con w hw c io]
  constructor
  · rintro ⟨d,⟨z,sym,tri⟩,l,r,inc,k⟩
    refine ⟨d u v,d,⟨fun x _ => z x,fun x _ y _ => sym x y,
      fun x _ y _ z _ => tri x y z⟩,rfl,by rwa [cost_eq a d l r],?_⟩
    intro h e he
    have g := read_edge a e he
    rw [a.weight e he,← r _ _ g]
    exact inc h _ g
  · rintro ⟨_,d,pm,_,k,inc⟩
    have sym := fun x y => pm.symm x (mem_univ _) y (mem_univ _)
    let l := Sym2.lift ⟨d,sym⟩
    have read : ∀ x y, G.Adj x y → l s(x,y) = d x y := fun _ _ _ => rfl
    refine ⟨d,⟨fun x => pm.zero x (mem_univ _),sym,
      fun x y z => pm.tri x (mem_univ _) y (mem_univ _) z (mem_univ _)⟩,l,read,?_,
      by rwa [← cost_eq a d l read]⟩
    intro h e he
    have m : e ∈ (E.map key).toFinset := by rw [a.list]; exact mem_edgeFinset.mpr he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    rw [← a.weight q hq]
    exact inc h q hq

theorem graph_decision (a : Input G w E) (con : G.Connected) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e)
    {u v : V} (sp : SP univ E u v) (io : Bool) :
    let m := G.edgeFinset.card
    ∃ f F r b, Built (m+1) m f F ∧ Count (m+1) m F r b ∧
      F.card ≤ m*(m+1) ∧ r ≤ m^2*(m+1) ∧ 2*b ≤ m*(m-1)*(m+1)^2 ∧
      ∀ c ≤ m, (Repair G w c io ↔ ∃ t, (c,t) ∈ F) := by
  have len : G.edgeFinset.card = E.length := by
    rw [← a.list,List.toFinset_card_of_nodup a.distinct,List.length_map]
  dsimp only
  rw [len]
  obtain ⟨f,F,r,b,B,C,rows,recs,work,e⟩ := bounded_decision sp (E.length+1) io
  exact ⟨f,F,r,b,B,C,rows,recs,work,fun c l =>
    (bridge a con hw u v io c).trans (e c (by omega)).2⟩

end Gilbert.GraphDecision
#print axioms Gilbert.GraphDecision.graph_decision
