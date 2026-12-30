import SixSite
namespace Gilbert.SixLocal
open Gilbert.Bivalued Gilbert.SixSite SimpleGraph Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]

def up (paid : Bool) (x : X) : ℤ :=
  if paid then (if x=0 then 0 else 6) else x.val

lemma up_range (b : Bool) (i : X) : 0 ≤ up b i ∧ up b i ≤ 6 := by
  unfold up; split_ifs <;> omega

lemma rise (b : Bool) (i : Fin 6) (h : i.val ≠ 0 ∨ b = false) :
    |up b i.castSucc - up b i.succ| ≤ 1 := by
  unfold up
  rw [abs_le]
  split_ifs <;> simp_all

lemma neutral {a : ℤ} (h : 0 ≤ a ∧ a ≤ 6) : |a-3| ≤ 3 ∧ |3-a| ≤ 3 := by
  rw [abs_le,abs_le]; omega

theorem internal (L : Layout H) (P : Ports H) : Local L P (unpaid H P) ∅ := by
  intro v
  let z := decide (v ∈ unpaid H P)
  let g := fun p : V × X => if p.1 = v then up z p.2 else 3
  refine ⟨g,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro p; unfold g; split
    · exact up_range _ _
    · norm_num
  · intro w i h
    by_cases m : w = v
    · subst w
      simp only [g,if_true]
      apply rise
      simpa [z] using h
    · simp [g,m]
  · intro d h
    by_cases m : d.fst = v
    · have y : v ∈ unpaid H P := mem_filter.mpr ⟨mem_univ _,d,m,h⟩
      have q := (proper (L.slot d)).2.2
      simp [g,A,B,m,z,y,up,q.1,q.2]
    · simp [g,A,B,m]
  · intro d a _
    have ne := a.ne
    change |(if d.fst = v then up z (right (L.slot d)) else 3) -
      (if d.snd = v then up z (left (L.slot d.symm)) else 3)| ≤ 3
    split_ifs with h k
    · exact (ne (h.trans k.symm)).elim
    · exact (neutral (up_range _ _)).1
    · exact (neutral (up_range _ _)).2
    · norm_num
  · simp [g,up]
  · cases e : z <;> simp [g,e,up]

end Gilbert.SixLocal
#print axioms Gilbert.SixLocal.internal
