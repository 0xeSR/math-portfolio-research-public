import ACSKPad
import ACSKRewiredInput
import ACSKRewireConnected
import ACSKRewireRows
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

def leafSupport {P:ℕ} (H:SimpleGraph T) (h:T) : SimpleGraph (T⊕Fin P) where
  Adj x y := match x,y with
    | .inl a,.inl b => H.Adj a b
    | .inl a,.inr _ => a=h
    | .inr _,.inl a => a=h
    | .inr _,.inr _ => False
  symm := by rintro (a|a) (b|b) he <;> first | exact he | exact he.symm
  loopless := ⟨by rintro (a|i);exact H.loopless.irrefl _;exact id⟩

instance {P:ℕ} (H:SimpleGraph T) [DecidableRel H.Adj] (h:T) : DecidableRel (leafSupport (P:=P) H h).Adj := by
  rintro (a|a) (b|b) <;> dsimp [leafSupport] <;> infer_instance

lemma leafSupport_connected {P:ℕ} (H:SimpleGraph T) (h:T) (hc:H.Connected) :
    (leafSupport (P:=P) H h).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl h,?_⟩
  let f : H→g(leafSupport (P:=P) H h) := ⟨Sum.inl,fun he=>he⟩
  rintro (a|i)
  · exact (hc.preconnected h a).map f
  · exact SimpleGraph.Adj.reachable (show (leafSupport H h).Adj (.inl h) (.inr i) from rfl)

theorem leaf_edge_card {P:ℕ} (H:SimpleGraph T) [DecidableRel H.Adj] (h:T) :
    (leafSupport (P:=P) H h).edgeFinset.card=H.edgeFinset.card+P := by
  rw [←withLeafEdges_card (P:=P) H.edgeFinset h]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset,withLeafEdges,mem_union,mem_image,mem_univ,true_and]
    constructor
    · intro he;cases x with
      | inl a => cases y with
        | inl b => exact Or.inl ⟨s(a,b),he,rfl⟩
        | inr i => exact Or.inr ⟨i, by change a=h at he;rw [he]⟩
      | inr i => cases y with
        | inl a => exact Or.inr ⟨i, by change a=h at he;rw [he,Sym2.eq_swap]⟩
        | inr j => exact he.elim
    · rintro (⟨e,he,hh⟩|⟨i,hh⟩)
      · induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩
          · subst x;subst y;exact he
          · subst x;subst y;exact he.symm
      · rcases Sym2.eq_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst x <;> subst y <;> rfl

lemma leaf_weight_adj {P:ℕ} (G:Graph T) (H:SimpleGraph T) (h:T) (k:ℕ)
    (hg:∀x y,0<G.weight x y↔H.Adj x y) (x y:T⊕Fin P) :
    0<(leafGraph G h k ∅).weight x y ↔ (leafSupport H h).Adj x y := by
  cases x <;> cases y <;> simp [leafGraph,leafSupport,hg] <;> split_ifs <;> simp_all

lemma lifted_core_degree {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (x:T) :
    (neigh G x).toFinset.card ≤ (neigh (leafGraph G h k S) (.inl x)).toFinset.card := by
  rw [←Finset.card_image_of_injective (neigh G x).toFinset (Sum.inl_injective : Function.Injective (Sum.inl (β:=Fin P)))]
  apply Finset.card_le_card
  intro y hy;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  exact List.mem_toFinset.mpr ((neigh_mem _ _ _).mpr ((neigh_mem G x v).mp (List.mem_toFinset.mp hv)))

lemma only_leaf_eligible {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S)
    (hm:∀ x,2<(neigh G x).toFinset.card) (x:T⊕Fin P)
    (hx:(neigh (leafGraph G h k S) x).toFinset.card ≤ 2*(neigh (leafGraph G h k S) (.inr i)).toFinset.card) :
    ∃ j,x=.inr j := by
  cases x with
  | inl a =>
    rw [leaf_neigh _ _ _ _ _ hi] at hx
    simp at hx
    have hc:=lifted_core_degree G h k S a
    have := hm a;omega
  | inr j => exact ⟨j,rfl⟩

def projectCore {P:ℕ} (G:Graph (T⊕Fin P)) : Graph T :=
 ⟨fun a b=>G.weight (.inl a) (.inl b),fun a b=>G.count (.inl a) (.inl b)⟩

theorem leaf_core_after_all {P:ℕ} (G:Graph T) (h:T) (k:ℕ) :
    projectCore (leafGraph (P:=P) G h k univ)=G := by cases G;rfl

#print axioms leaf_edge_card
#print axioms only_leaf_eligible
#print axioms leaf_core_after_all
end
end ACSKGraph
