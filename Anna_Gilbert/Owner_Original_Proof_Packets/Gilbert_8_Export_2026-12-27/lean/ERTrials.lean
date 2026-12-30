import ERFrontier
import ERTilt
/-! Count unexposed pairs only once, regardless of the order of
the endpoints. Every new vertex requires at least one success. -/
namespace Gilbert.ERTrials
open Gilbert.ERLaw Gilbert.ERFrontier Gilbert.ERTilt Finset
open scoped Classical
variable {n : ℕ} (b : SampleSpace n) (w : Fin n) (r : ℕ)

def order (U : Finset (Fin n)) (i : Pair n) :=
  if i.1.1 ∈ U then i.1 else i.1.swap

lemma ordered (U : Finset (Fin n)) : Function.Injective (order U) := by
  rintro ⟨⟨x,y⟩,a⟩ ⟨⟨u,v⟩,c⟩ h
  change x<y at a
  change u<v at c
  unfold order at h
  split_ifs at h <;> simp at h ⊢ <;> omega

lemma size : (boundary b w r).card ≤ (layer b w r).card*n := by
  let X := layer b w r
  have k : (boundary b w r).image (order X) ⊆ X ×ˢ univ := by
    intro p m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    unfold order
    split
    · assumption
    · rename_i out
      exact ((mem_filter.mp h).2.resolve_left (fun a => out a.1)).1
  have t := card_le_card k
  rw [card_image_of_injective _ (ordered X),card_product,card_univ,Fintype.card_fin] at t
  exact t

lemma enough : (layer b w (r+1)).card ≤ (successes b (boundary b w r)).card := by
  let U := layer b w r
  have k : layer b w (r+1) ⊆
      (successes b (boundary b w r)).image (fun i => (order U i).2) := by
    intro v a
    have out := (mem_sdiff.mp a).2
    have ne : v ∉ U := fun q => out (mem_sdiff.mp q).1
    obtain ⟨x,m,h⟩ := previous b w r v a
    rcases h with ⟨z,e⟩|⟨z,e⟩
    · refine mem_image.mpr ⟨⟨(v,x),z⟩,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,Or.inr ⟨m,out⟩⟩,e⟩,?_⟩
      simp [order,ne]
    · refine mem_image.mpr ⟨⟨(x,v),z⟩,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,Or.inl ⟨m,out⟩⟩,e⟩,?_⟩
      simp [order,U,m]
  exact (card_le_card k).trans card_image_le

end Gilbert.ERTrials
#print axioms Gilbert.ERTrials.enough
