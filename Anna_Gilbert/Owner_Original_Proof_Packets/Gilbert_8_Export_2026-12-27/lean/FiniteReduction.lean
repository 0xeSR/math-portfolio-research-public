import Network

/-! Finite-target version of the reduction, including its parameter bound.
Isolated vertices can be removed before constructing the repair instance. -/
namespace Gilbert.FiniteReduction
open Gilbert.CliqueCut Gilbert.CliqueCut.Pt Gilbert.Network Gilbert.Cut Finset SimpleGraph

lemma transfer {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G →g H) (g : H →g G)
    (inv : ∀ x y, H.Adj x y → f (g x) = x)
    {a b : A} {x y : B} (hx : g x = a) (hy : g y = b) {k L : ℕ}
    (h : ∃ F, F.card ≤ k ∧ BoundedCut G a b L F) :
    ∃ D, D.card ≤ k ∧ BoundedCut H x y L D := by
  classical
  obtain ⟨F,size,sub,cut⟩ := h
  let D := F.image (Sym2.map f)
  refine ⟨D,card_image_le.trans size,?_,?_⟩
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    induction t using Sym2.inductionOn with
    | _ u v => exact f.map_adj (show G.Adj u v from sub ht)
  · let lift : (H.deleteEdges ↑D) →g (G.deleteEdges ↑F) :=
      { toFun := g
        map_rel' := by
          intro u v h
          rw [SimpleGraph.deleteEdges_adj] at h ⊢
          refine ⟨g.map_adj h.1,?_⟩
          intro bad
          apply h.2
          refine mem_image.mpr ⟨s(g u,g v),bad,?_⟩
          change s(f (g u),f (g v)) = s(u,v)
          rw [inv u v h.1,inv v u h.1.symm] }
    have c : ∀ q : (G.deleteEdges ↑F).Walk (g x) (g y), L < q.length := by
      rw [hx,hy]
      exact cut
    intro p
    simpa only [SimpleGraph.Walk.length_map] using c (p.map lift)

variable (I : Inst)
abbrev Core := {v : W I // active I v}
def graph := (Gr I).comap (Subtype.val : Core I → W I)
def start : Core I := ⟨.inl S,True.intro⟩
def finish : Core I := ⟨.inl T,True.intro⟩
def inc : graph I →g Gr I := SimpleGraph.Hom.comap _ _

open Classical in
noncomputable def trim (x : W I) : Core I :=
  if h : active I x then ⟨x,h⟩ else start I

lemma trim_id (x : W I) (h : active I x) : inc I (trim I x) = x := by
  rw [trim,dif_pos h]
  rfl

noncomputable def proj : Gr I →g graph I where
  toFun := trim I
  map_rel' := by
    intro x y h
    change (Gr I).Adj (inc I (trim I x)) (inc I (trim I y))
    rwa [trim_id I x (active_of_adj I h),trim_id I y (active_of_adj I h.symm)]

lemma inverse (v : Core I) : proj I (inc I v) = v := Subtype.ext (trim_id I v.val v.property)

theorem finite_cut : I.Clique ↔
    ∃ D, D.card ≤ I.K ∧ BoundedCut (graph I) (start I) (finish I) I.ell D := by
  rw [clique_iff_cut]
  constructor
  · exact transfer (x:=start I) (y:=finish I) (proj I) (inc I) (fun x _ _ => inverse I x) rfl rfl
  · exact transfer (inc I) (proj I) (fun x _ h => trim_id I x (active_of_adj I h))
      (inverse I (start I)) (inverse I (finish I))

abbrev Target := Vtx (Core I) I.K
def targetGraph := G' (graph I) (start I) (finish I) I.K
noncomputable def weights := wt (Core I) I.K I.ell

theorem finite_reduction [Finite I.U] :
    Finite (Target I) ∧ I.K ≤ 2 * (I.k * I.k * (I.k + 1)) + I.k ∧
    (I.Clique ↔ ∃ M, M.card ≤ I.K ∧ MRFeasible (targetGraph I) (weights I) M) ∧
    (I.Clique ↔ ∃ M, M.card ≤ I.K ∧ IOMRFeasible (targetGraph I) (weights I) M) := by
  classical
  letI : Finite (Core I) := (finite_active I).to_subtype
  have h := reduction (graph I) (start I) (finish I) I.K I.ell
  exact ⟨inferInstance,parameter_bound I,(finite_cut I).trans h.1.symm,(finite_cut I).trans h.2.symm⟩

end Gilbert.FiniteReduction
#print axioms Gilbert.FiniteReduction.finite_reduction
