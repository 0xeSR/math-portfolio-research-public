import SPComplete
/-! A completion edge imposes no constraints at any budget. -/
namespace Gilbert.FreeLeaf
open Gilbert.SPExact Gilbert.SPComplete Gilbert.Network Gilbert.IntervalCharge
open Gilbert.IntervalExistence Finset
variable {V : Type*} [DecidableEq V]

theorem empty_iff (u v : V) (ne : u ≠ v) (x : ℝ) (c : ℕ) (io : Bool) :
    Feas {u,v} [] u v x c io ↔ 0 ≤ x := by
  constructor
  · rintro ⟨d,p,rfl,_⟩
    exact pm_nonneg p (by simp) (by simp)
  · intro h
    obtain ⟨d,p,k,_⟩ := (leaf_iff u v ne x x 0 io).mpr ⟨h,Or.inl rfl⟩
    exact ⟨d,p,k,by simp [cost],by simp⟩

theorem free (M : ℕ) {u v : V} (ne : u ≠ v) (io : Bool) :
    Certified M 1 (fun x c => Feas {u,v} [] u v x c io) := by
  let f := fun x : ℝ => if 0 ≤ x then 0 else M
  have eq (x : ℝ) (c : ℕ) (l : c < M) : f x ≤ c ↔ 0 ≤ x := by
    unfold f; split
    · exact iff_of_true (Nat.zero_le _) (by assumption)
    · exact iff_of_false l.not_ge (by assumption)
  have sh : ∀ c, c < M → Shape (fun x => f x ≤ c) := by
    intro c hc
    apply transport (one ⟨0,0,True,le_rfl⟩)
    intro x
    simp [Mem,eq x c hc]
  obtain ⟨F,t⟩ := starts sh
  have zero : ∀ p ∈ F, p.2 = 0 := by
    intro p hp
    obtain ⟨l,pos,_,k⟩ := t.valid p hp
    apply le_antisymm _ pos
    apply k 0 le_rfl
    intro x a _
    exact (eq x p.1 l).mpr (by simpa [min_eq_right pos] using a)
  have b := Built.leaf t (fun p a q d e => Prod.ext e ((zero p a).trans (zero q d).symm))
  exact ⟨_,_,_,_,b,.leaf b,fun x c l => (eq x c l).trans (empty_iff u v ne x c io).symm,sh⟩
end Gilbert.FreeLeaf
#print axioms Gilbert.FreeLeaf.free
