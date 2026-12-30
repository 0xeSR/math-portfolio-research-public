import ERForest
import ERGeometry
/-! Component-size estimates by deterministic seed prefixes. -/
namespace Gilbert.ERClosure
open Gilbert.ERLaw Gilbert.ERForest Gilbert.ERGeometry Finset SimpleGraph
open scoped Classical
variable {n : ℕ} (b : SampleSpace n) (A : Finset (Fin n))

lemma seeds (r : ℕ) : A ⊆ grow b A r := by
  induction r with
  | zero => exact Subset.refl _
  | succ r ih => exact ih.trans (inc b A r)

lemma increasing : Monotone (grow b A) := monotone_nat_of_le_succ (inc b A)

lemma closed_size (r : ℕ) :
    r ≤ (grow b A r).card ∨ grow b A (r+1) = grow b A r := by
  induction r with
  | zero => exact Or.inl (by omega)
  | succ r ih =>
    by_cases k : grow b A (r+1) = grow b A r
    · right
      rw [grow]
      conv_lhs => rw [k]
      rfl
    have u := ih.resolve_right k
    have t := card_lt_card (show grow b A r ⊂ grow b A (r+1) from
      ⟨inc b A _,fun h => k (Subset.antisymm h (inc b A _))⟩)
    exact Or.inl (by omega)

lemma stable : grow b A (n+1) = grow b A n := by
  have v : (grow b A (n+1)).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  rcases closed_size b A n with h|h
  · exact (eq_of_subset_of_card_le (inc b A n) (v.trans h)).symm
  · exact h

lemma spread {r : ℕ} (h : grow b A (r+1) = grow b A r)
    {x y : Fin n} (a : x ∈ A) (t : (graph b).Reachable y x) : y ∈ grow b A r := by
  obtain ⟨p⟩ := t
  induction p with
  | nil => exact seeds b A r a
  | cons e p ih =>
    rw [← h,grow]
    exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨_,ih a,e⟩⟩

lemma lower (v : Fin n) {r : ℕ} {m : ℕ} (l : m ≤ r)
    (x : Fin m ↪ Fin n) (t : ∀ i, (graph b).Reachable (x i) v) :
    m ≤ (grow b {v} r).card := by
  rcases closed_size b {v} r with h|h
  · exact l.trans h
  · have a : univ.map x ⊆ grow b {v} r := by
      intro j z
      obtain ⟨i,_,rfl⟩ := mem_map.mp z
      exact spread b _ h (mem_singleton_self v) (t i)
    simpa using card_le_card a

def initial (n j : ℕ) := univ.filter (fun x : Fin n => x.val < j)

lemma contained (x : Fin n) (r : ℕ) : x ∈ grow b A r →
    ∃ u ∈ A, (graph b).Reachable x u := by
  induction r generalizing x with
  | zero => exact fun a => ⟨x,a,Reachable.refl _⟩
  | succ r ih =>
    intro m
    rw [grow] at m
    rcases (mem_filter.mp m).2 with g|⟨y,t,e⟩
    · exact ih _ g
    obtain ⟨u,k,d⟩ := ih _ t
    exact ⟨u,k,e.reachable.trans d⟩

lemma step (j : Fin n) :
    (grow b (initial n (j.val+1)) n).card ≤
    (grow b (initial n j) n).card + (giant b).N := by
  let U := univ.filter fun y => (graph b).Reachable j y
  have a : grow b (initial n (j.val+1)) n ⊆ grow b (initial n j) n ∪ U := by
    intro x k
    obtain ⟨y,l,h⟩ := contained b _ _ _ k
    have t := (mem_filter.mp l).2
    by_cases e : y=j
    · subst y; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    · exact mem_union_left _ (spread b _ (stable b _) (mem_filter.mpr ⟨mem_univ _,by omega⟩) h)
  have c : U.card ≤ (giant b).N := by
    obtain ⟨C,_,m,u⟩ := giant_max b (by have := j.isLt; omega)
    let D := (graph b).connectedComponentMk j
    have g : U ⊆ D.supp.toFinset := by
      intro y hy
      rw [Set.mem_toFinset]
      exact ConnectedComponent.sound (mem_filter.mp hy).2.symm
    rw [m]
    refine (card_le_card g).trans (le_trans ?_ (u D))
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact le_rfl
  exact (card_le_card a).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

lemma intermediate {T : ℝ} (p : 0 < T) (l : T ≤ n) :
    ∃ i : Fin n, T ≤ ((grow b (initial n (i.val+1)) n).card:ℝ) ∧
      ((grow b (initial n (i.val+1)) n).card:ℝ) ≤ T+(giant b).N := by
  let f := fun j => ((grow b (initial n j) n).card:ℝ)
  have top : T ≤ f n := by
    have h := card_le_card (seeds b (initial n n) n)
    have k : n ≤ (grow b (initial n n) n).card := by simpa [initial] using h
    exact l.trans (by unfold f; exact_mod_cast k)
  have zero : f 0 = 0 := by
    have k : grow b (initial n 0) n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x m
      obtain ⟨u,d,_⟩ := contained b _ _ _ m
      simp [initial] at d
    simp [f,k]
  have a : ∃ j, T ≤ f j := ⟨n,top⟩
  have sz := Nat.find_min' a top
  have ge := Nat.find_spec a
  cases e : Nat.find a with
  | zero => rw [e,zero] at ge; linarith
  | succ j =>
    rw [e] at sz ge
    have r : f j < T := lt_of_not_ge (Nat.find_min a (show j < Nat.find a by omega))
    have k := step b ⟨j,sz⟩
    refine ⟨⟨j,sz⟩,ge,?_⟩
    refine le_trans ?_ (add_le_add r.le (le_refl ((giant b).N:ℝ)))
    unfold f
    exact_mod_cast k

end Gilbert.ERClosure
#print axioms Gilbert.ERClosure.intermediate
