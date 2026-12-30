import AffineLabels
import Mathlib.Data.Finset.Card
namespace MajoranaAffine
variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem commute_pair_occupancy (a b : A) (x : A→Bool) (h : cutPhase x a b=false) : x a=x b := by
  unfold cutPhase at h
  cases ha:x a <;> cases hb:x b <;> simp_all

theorem balanced_matched_union (S T U : Finset A) (f : A→A)
    (hU : U⊆S∪T)
    (hf : ∀a∈S,f a∈T) (hinj : Set.InjOn f (S:Set A))
    (hpair : ∀a∈S,a∈U↔f a∈U) (hbal : (S∩U).card=(T∩U).card) :
    U=(S∩U)∪(S∩U).image f := by
  have hsub : (S∩U).image f⊆T∩U := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have ha' := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨hf a ha'.1,(hpair a ha'.1).1 ha'.2⟩
  have hcard : ((S∩U).image f).card=(S∩U).card :=
    Finset.card_image_of_injOn (hinj.mono (fun _ ha=>(Finset.mem_inter.mp ha).1))
  have himage : (S∩U).image f=T∩U := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [himage]
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp (hU ha) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,ha⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with h|h <;> exact (Finset.mem_inter.mp h).2

theorem paired_union_balanced (S T W : Finset A) (f : A→A)
    (hST : Disjoint S T) (hW : W⊆S) (hf : ∀a∈S,f a∈T)
    (hinj : Set.InjOn f (S:Set A)) :
    (S∩(W∪W.image f))=W ∧ (T∩(W∪W.image f))=W.image f ∧
    (S∩(W∪W.image f)).card=(T∩(W∪W.image f)).card := by
  have hfs : W.image f⊆T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact hf a (hW ha)
  have h1 : S∩(W∪W.image f)=W := by
    ext a
    constructor
    · intro ha
      obtain ⟨hs,hu⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_union.mp hu with hw|hw
      · exact hw
      · exact False.elim (Finset.disjoint_left.mp hST hs (hfs hw))
    · intro ha
      exact Finset.mem_inter.mpr ⟨hW ha,Finset.mem_union_left _ ha⟩
  have h2 : T∩(W∪W.image f)=W.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨ht,hu⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_union.mp hu with hw|hw
      · exact False.elim (Finset.disjoint_left.mp hST (hW hw) ht)
      · exact hw
    · intro ha
      exact Finset.mem_inter.mpr ⟨hfs ha,Finset.mem_union_right _ ha⟩
  refine ⟨h1,h2,?_⟩
  rw [h1,h2,Finset.card_image_of_injOn (hinj.mono (fun _ ha=>hW ha))]

theorem matched_union_pair_occupancy (S T W : Finset A) (f : A→A)
    (hST : Disjoint S T) (hW : W⊆S) (hf : ∀a∈S,f a∈T)
    (hinj : Set.InjOn f (S:Set A)) (a : A) (ha : a∈S) :
    a∈W∪W.image f ↔ f a∈W∪W.image f := by
  have hh := paired_union_balanced S T W f hST hW hf hinj
  have h1 : a∈W∪W.image f ↔ a∈W := by
    constructor
    · intro h; have he : a∈S∩(W∪W.image f) := Finset.mem_inter.mpr ⟨ha,h⟩; rwa [hh.1] at he
    · exact fun h=>Finset.mem_union_left _ h
  have h2 : f a∈W∪W.image f ↔ f a∈W.image f := by
    constructor
    · intro h; have he : f a∈T∩(W∪W.image f) := Finset.mem_inter.mpr ⟨hf a ha,h⟩; rwa [hh.2.1] at he
    · exact fun h=>Finset.mem_union_right _ h
  rw [h1,h2]
  constructor
  · exact fun h=>Finset.mem_image_of_mem f h
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    have hh' : b=a := hinj (hW hb) ha he
    rwa [←hh']

#print axioms commute_pair_occupancy
#print axioms balanced_matched_union
#print axioms paired_union_balanced
#print axioms matched_union_pair_occupancy
end MajoranaAffine
