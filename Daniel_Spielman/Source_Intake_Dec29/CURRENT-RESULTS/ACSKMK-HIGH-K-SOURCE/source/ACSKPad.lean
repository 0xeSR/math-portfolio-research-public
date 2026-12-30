import ACSKGram
import ACSKRewireStatic
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- A core graph with P unit pendant leaves on h; S lists the deleted leaves. -/
def leafGraph {P : ℕ} (G : Graph T) (h:T) (k:ℕ) (S : Finset (Fin P)) : Graph (T⊕Fin P) :=
  ⟨fun x y=> match x,y with
    | .inl a,.inl b=>G.weight a b
    | .inl a,.inr b=>if a=h ∧ b∉S then 1 else 0
    | .inr a,.inl b=>if b=h ∧ a∉S then 1 else 0
    | .inr _,.inr _=>0,
   fun x y=> match x,y with
    | .inl a,.inl b=>G.count a b
    | .inl a,.inr b=>if a=h ∧ b∉S then k else 0
    | .inr a,.inl b=>if b=h ∧ a∉S then k else 0
    | .inr _,.inr _=>0⟩

theorem leaf_neigh {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S) :
    neigh (leafGraph G h k S) (.inr i)=[.inl h] := by
  let l:=neigh (leafGraph G h k S) (.inr i)
  have hn:l.Nodup := neigh_uniq _ _
  have hmem (x:T⊕Fin P) : x∈l ↔ x=.inl h := by
    rw [show x∈l ↔ 0<(leafGraph G h k S).weight (.inr i) x by exact neigh_mem _ _ _]
    cases x <;> simp [leafGraph,hi] <;> split_ifs <;> simp_all
  cases he : l with
  | nil => have := (hmem (.inl h)).mpr rfl;rw [he] at this;contradiction
  | cons b bs =>
    have hb : b=.inl h := (hmem b).mp (by rw [he];simp)
    have hb' : bs=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have x := (hmem y).mp (by rw [he];simp [hy])
      rw [he,List.nodup_cons] at hn
      exact hn.1 ((hb.trans x.symm).symm ▸ hy)
    change l=_
    rw [he,hb,hb']

theorem leaf_exact_step {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S) :
    pivotLaw k (leafGraph G h k S) (.inr i) (neigh (leafGraph G h k S) (.inr i)) =
        pureL (leafGraph G h k (insert i S)) := by
  rw [leaf_neigh _ _ _ _ _ hi]
  have he : updated (leafGraph G h k S) (.inr i) []=leafGraph G h k (insert i S) := by
    apply congrArg₂ Graph.mk <;> funext x y <;> cases x <;> cases y <;>
      simp [updated,leafGraph,fillW,fillC] <;> split_ifs <;> simp_all
  simp [pivotLaw,grouped,starLaw,mapL,pureL,he]

theorem leaf_coordinate_zero {P:ℕ} (G:Graph T) (h a:T) (ha:a≠h) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) :
    diagCol (leafGraph G h k S) (.inr i) (.inl a)=0 := by
  simp [diagCol,leafGraph,ha]

/-- On the still-active core, removing every leaf recovers exactly the
input weights and split multiplicities, not just an equal quadratic form. -/
theorem core_recovered {P:ℕ} (G : Graph T) (h:T) (k:ℕ) (x y:T) :
    (leafGraph (P:=P) G h k univ).weight (.inl x) (.inl y)=G.weight x y ∧
    (leafGraph (P:=P) G h k univ).count (.inl x) (.inl y)=G.count x y := ⟨rfl,rfl⟩

/-- Count the actual nonloop core edges and all new leaf edges in the
padded graph. The two families are disjoint and injective. -/
def withLeafEdges {P:ℕ} (s : Finset (Sym2 T)) (h:T) : Finset (Sym2 (T⊕Fin P)) :=
  (s.image (Sym2.map Sum.inl)) ∪ (univ.image (fun i : Fin P=>s(Sum.inl h,Sum.inr i)))

theorem withLeafEdges_card {P:ℕ} (s : Finset (Sym2 T)) (h:T) : (withLeafEdges (P:=P) s h).card=s.card+P := by
  classical
  unfold withLeafEdges
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
    rw [Finset.card_image_of_injective _ (by intro a b he;simpa [Sym2.eq_iff] using he)]
    simp
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨i,_,he⟩:=Finset.mem_image.mp hy
    induction e using Sym2.ind with
    | _ a b => simp [Sym2.eq_iff] at he

#print axioms leaf_exact_step
#print axioms leaf_coordinate_zero
#print axioms core_recovered
#print axioms withLeafEdges_card
end
end ACSKGraph
