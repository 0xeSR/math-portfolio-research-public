import Mathlib
namespace Gilbert.BitOrder

class Listing (V : Type) where
  xs : List V
  cover : ∀ x, x ∈ xs

open Listing
instance (n : ℕ) : Listing (Fin n) := ⟨List.finRange n,by simp⟩
instance : Listing Bool := ⟨[true,false],by intro x; cases x <;> simp⟩
variable {U V : Type}
instance [Listing U] [Listing V] : Listing (U × V) :=
  ⟨(xs (V:=U)) ×ˢ (xs (V:=V)),by intro p; exact List.mem_product.mpr ⟨cover _,cover _⟩⟩
instance [Listing U] [Listing V] : Listing (U ⊕ V) :=
  ⟨xs.map Sum.inl ++ xs.map Sum.inr,by intro p; cases p <;> simp [cover]⟩
instance [Listing U] {p : U → Prop} [DecidablePred p] : Listing (Subtype p) :=
  ⟨(xs (V:=U)).filterMap (fun x => if h : p x then some ⟨x,h⟩ else none),by
    intro x
    exact List.mem_filterMap.mpr ⟨x.val,cover _,by simp [x.property]⟩⟩

structure Order (V : Type) where
  vs : List V
  uniq : vs.Nodup
  all : ∀ v, v ∈ vs

def fromCodes [Listing U] [DecidableEq V] (g : U → Option V)
    (h : ∀ v, ∃ x, g x = some v) : Order V where
  vs := (xs.filterMap g).dedup
  uniq := List.nodup_dedup _
  all v := by
    obtain ⟨x,e⟩ := h v
    exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x,cover _,e⟩)

theorem length [Finite V] (o : Order V) : o.vs.length = Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  have h : o.vs.toFinset = Finset.univ := by ext; simp [o.all]
  rw [← List.toFinset_card_of_nodup o.uniq,h,Finset.card_univ,Nat.card_eq_fintype_card]

end Gilbert.BitOrder
#print axioms Gilbert.BitOrder.length
