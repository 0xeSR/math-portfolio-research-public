import IntegerBands

/-! A separated list has exactly as many entries as any separated
family of closed intervals representing the same subset of the line. -/
namespace Gilbert.CompactRows
open Gilbert.IntegerBands Gilbert.MergeIntervals Gilbert.IntervalExistence
open Finset
open scoped Classical

noncomputable def familyOf (L : Row) := (L.map band).toFinset

lemma represents (L : Row) (x : ℝ) : Contains L x ↔ Hits (familyOf L) x := by
  simp [Contains,Hits,familyOf]

lemma separated (L : Row) (h : SortedOut L) :
    Valid (familyOf L) ∧ Separate (familyOf L) ∧ (familyOf L).card = L.length := by
  have a : Valid (familyOf L) := by
    intro i m
    obtain ⟨k,q,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact h.1 k q
  have dis : (L.map band).Pairwise (fun i j => ¬Cross i j) :=
    List.pairwise_map.mpr h.2
  have irr : (L.map band).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have m := a _ (List.mem_toFinset.mpr (List.getElem_mem (l:=L.map band) hi))
    have k := List.pairwise_iff_getElem.mp dis i j hi hj lt
    rw [← eq] at k
    exact k ⟨_,left_mem m,left_mem m⟩
  refine ⟨a,?_,by unfold familyOf; rw [List.toFinset_card_of_nodup irr,List.length_map]⟩
  intro i u j v k
  obtain ⟨x,l,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp u)
  obtain ⟨y,m,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp v)
  rcases lt_trichotomy x y with t|t|t
  · exact (List.pairwise_iff_getElem.mp dis x y l m t k).elim
  · subst y; rfl
  · obtain ⟨z,p,q⟩ := k
    exact (List.pairwise_iff_getElem.mp dis y x m l t ⟨z,q,p⟩).elim

theorem length_eq (L : Row) (h : SortedOut L) {F : Family} (v : Valid F)
    (d : Separate F) (r : ∀ x, Contains L x ↔ Hits F x) : L.length = F.card := by
  obtain ⟨a,b,c⟩ := separated L h
  let f := fun x => if Hits F x then (0:ℕ) else 1
  have k : ∀ x, f x ≤ 0 ↔ Hits F x := by intro x; simp [f]
  have sh : ∀ n, n < 1 → Shape (fun x => f x ≤ n) := by
    intro n hn
    have z : n = 0 := by omega
    subst n; exact ⟨F,k⟩
  obtain ⟨T,t⟩ := starts sh
  have eq := (rows t (c:=0) (by decide) (.endAt d) v k).1
  have y := (rows t (c:=0) (by decide) (.endAt b) a (fun x =>
    (k x).trans ((r x).symm.trans (represents L x)))).1
  exact c.symm.trans (y.trans eq.symm)

end Gilbert.CompactRows
#print axioms Gilbert.CompactRows.length_eq
