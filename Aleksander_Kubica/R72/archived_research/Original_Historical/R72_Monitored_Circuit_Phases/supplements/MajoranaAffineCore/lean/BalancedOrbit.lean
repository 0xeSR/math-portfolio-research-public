import ConnectedSwaps
import Mathlib.Data.Fintype.EquivFin
open Equiv
namespace MajoranaAffine
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def support (x : A→Bool) : Finset A := Finset.univ.filter (fun i=>x i=true)

omit [DecidableEq A] in
theorem mem_support (x : A→Bool) (i : A) : i∈support x↔x i=true := by simp [support]

theorem translation_support (v x : A→Bool) :
    support (translate v x)=(support v\support x)∪(support x\support v) := by
  ext i
  simp only [mem_support,Finset.mem_union,Finset.mem_sdiff,translate]
  cases v i <;> cases x i <;> decide

theorem balanced_iff_translated_card (v x : A→Bool) :
    (support (translate v x)).card=(support v).card ↔
    (support x∩support v).card=(support x\support v).card := by
  rw [translation_support,Finset.card_union_of_disjoint]
  · have hh := Finset.card_sdiff_add_card_inter (support v) (support x)
    rw [Finset.inter_comm] at hh
    omega
  · rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1

theorem permutation_support_card (e : Perm A) (x : A→Bool) :
    (support (fun i=>x (e.symm i))).card=(support x).card := by
  have h : support (fun i=>x (e.symm i))=(support x).image e := by
    ext i
    rw [mem_support,Finset.mem_image]
    constructor
    · intro hi
      exact ⟨e.symm i,(mem_support x _).2 hi,e.apply_symm_apply i⟩
    · rintro ⟨j,hj,rfl⟩
      simpa using (mem_support x j).1 hj
  rw [h,Finset.card_image_of_injective _ e.injective]

theorem equal_card_permutation (S T : Finset A) (h : S.card=T.card) :
    ∃ e : Perm A,∀i,i∈S↔e i∈T := by
  let f : S≃T := Finset.equivOfCardEq h
  have hc : Fintype.card {i : A // i∉S}=Fintype.card {i : A // i∉T} := by
    have h1 : Fintype.card {i : A // i∉S} = Fintype.card A - S.card := by
      have he := Fintype.card_congr (Equiv.sumCompl (fun i : A=>i∈S))
      simp only [Fintype.card_sum,Fintype.card_coe] at he
      omega
    have h2 : Fintype.card {i : A // i∉T} = Fintype.card A - T.card := by
      have he := Fintype.card_congr (Equiv.sumCompl (fun i : A=>i∈T))
      simp only [Fintype.card_sum,Fintype.card_coe] at he
      omega
    rw [h1,h2,h]
  let fc : {i : A // i∉S}≃{i : A // i∉T} := Fintype.equivOfCardEq hc
  let e : Perm A := (Equiv.sumCompl (fun i : A=>i∈S)).symm.trans ((Equiv.sumCongr f fc).trans (Equiv.sumCompl (fun i : A=>i∈T)))
  refine ⟨e,?_⟩
  intro i
  by_cases hi : i∈S
  · have hval : e i=(f ⟨i,hi⟩ : A) := by simp [e,Equiv.sumCompl_symm_apply_of_pos hi]
    rw [hval]
    simp [hi]
  · have hval : e i=(fc ⟨i,hi⟩ : A) := by simp [e,Equiv.sumCompl_symm_apply_of_neg hi]
    rw [hval]
    simp only [hi,false_iff]
    exact (fc ⟨i,hi⟩).property

theorem balanced_permutation_orbit (v x : A→Bool) :
    (support x∩support v).card=(support x\support v).card ↔
    ∃ e : Perm A, translate v (fun i=>v (e.symm i))=x := by
  rw [←balanced_iff_translated_card]
  constructor
  · intro h
    obtain ⟨e,he⟩ := equal_card_permutation (support v) (support (translate v x)) h.symm
    have hh : (fun i=>v (e.symm i))=translate v x := by
      funext i
      have hi := he (e.symm i)
      rw [e.apply_symm_apply] at hi
      simp only [mem_support] at hi
      cases hv:v (e.symm i) <;> cases hx:translate v x i <;> simp_all
    exact ⟨e,by rw [hh,translate_involution]⟩
  · rintro ⟨e,he⟩
    rw [←he,translate_involution,permutation_support_card]

theorem connected_balanced_orbit (E : A→A→Prop) (hconn : ∀a b,EdgePath E a b) (v x : A→Bool) :
    (support x∩support v).card=(support x\support v).card ↔
    ∃ e : Subgroup.closure (swapGenerators E), translate v (fun i=>v ((e:Perm A).symm i))=x := by
  rw [balanced_permutation_orbit]
  constructor
  · rintro ⟨e,he⟩
    have hm : e∈Subgroup.closure (swapGenerators E) := by rw [connected_swaps_generate_all E hconn];trivial
    exact ⟨⟨e,hm⟩,he⟩
  · rintro ⟨e,he⟩; exact ⟨e,he⟩

#print axioms mem_support
#print axioms translation_support
#print axioms balanced_iff_translated_card
#print axioms permutation_support_card
#print axioms equal_card_permutation
#print axioms balanced_permutation_orbit
#print axioms connected_balanced_orbit
end
end MajoranaAffine
