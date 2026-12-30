import ERBits
/-! Unexposed pairs crossing from the current sphere to the exterior.
Flipping any of these bits preserves all earlier balls. -/
namespace Gilbert.ERFrontier
open Gilbert.ERLaw Gilbert.ERBits SimpleGraph Finset
open scoped Classical
variable {n : ℕ} (b : SampleSpace n) (w : Fin n)

noncomputable def seen (r : ℕ) :=
  univ.filter fun x => ∃ p : (graph b).Walk x w, p.length < r

noncomputable def layer (r : ℕ) := seen b w (r+1) \ seen b w r

lemma seen_iff (r : ℕ) (x : Fin n) : x ∈ seen b w r ↔
    (graph b).Reachable w x ∧ (graph b).dist w x < r := by
  simp only [seen,mem_filter,mem_univ,true_and]
  rw [dist_comm]
  constructor
  · rintro ⟨p,h⟩; exact ⟨p.reachable.symm,(dist_le p).trans_lt h⟩
  · rintro ⟨k,h⟩
    obtain ⟨p,u⟩ := k.symm.exists_walk_length_eq_dist
    exact ⟨p,u.trans_lt h⟩

lemma layer_eq (r : ℕ) : layer b w r = univ.filter
    (fun x => (graph b).Reachable w x ∧ (graph b).dist w x = r) := by
  ext x
  simp only [layer,mem_sdiff,seen_iff,mem_filter,mem_univ,true_and]
  by_cases k : (graph b).Reachable w x <;> simp [k]; omega

lemma base : layer b w 0 = {w} := by
  ext x
  rw [layer_eq,mem_singleton,mem_filter,dist_eq_zero_iff_eq_or_not_reachable]
  constructor
  · rintro ⟨_,a,h|h⟩
    · exact h.symm
    · exact (h a).elim
  · rintro rfl
    exact ⟨mem_univ _,Reachable.refl _,Or.inl rfl⟩

lemma previous (r : ℕ) (v : Fin n) (a : v ∈ layer b w (r+1)) :
    ∃ x ∈ layer b w r, (graph b).Adj v x := by
  obtain ⟨i,j⟩ := mem_sdiff.mp a
  obtain ⟨p,h⟩ := (mem_filter.mp i).2
  cases p with
  | nil =>
    exact (j (mem_filter.mpr ⟨mem_univ _,.intro .nil (by simp)⟩)).elim
  | @cons _ x _ e p =>
    rw [Walk.length_cons] at h
    refine ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,p,by omega⟩,?_⟩,e⟩
    intro k
    obtain ⟨q,hq⟩ := (mem_filter.mp k).2
    exact j (mem_filter.mpr ⟨mem_univ _,q.cons e,by rw [Walk.length_cons]; omega⟩)

lemma expand (r : ℕ) (v : Fin n) : v ∈ seen b w (r+1) ↔
    v = w ∨ ∃ x ∈ seen b w r, (graph b).Adj v x := by
  simp only [seen,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons e p =>
      rw [Walk.length_cons] at h
      exact Or.inr ⟨_,⟨p,by omega⟩,e⟩
  · rintro (rfl|⟨x,⟨p,hp⟩,e⟩)
    · exact ⟨.nil,by simp⟩
    · exact ⟨p.cons e,by rw [Walk.length_cons]; omega⟩

lemma adjacent (i : Pair n) (x y : Fin n) (a : y ≠ i.1.1) (c : y ≠ i.1.2) :
    (graph (flip i b)).Adj x y ↔ (graph b).Adj x y := by
  have a1 (h : x < y) : (⟨(x,y),h⟩ : Pair n) ≠ i :=
    fun e => c (congrArg (fun j : Pair n => j.1.2) e)
  have a2 (h : y < x) : (⟨(y,x),h⟩ : Pair n) ≠ i :=
    fun e => a (congrArg (fun j : Pair n => j.1.1) e)
  simp [graph,ERBits.flip,a1,a2]

lemma preserve {r : ℕ} (i : Pair n) (a : i.1.1 ∉ seen b w r) (c : i.1.2 ∉ seen b w r) :
    ∀ j ≤ r+1, seen (flip i b) w j = seen b w j := by
  intro j
  induction j with
  | zero => intro _; simp [seen]
  | succ j ih =>
    intro h
    ext v
    rw [expand,expand,ih (by omega)]
    have k (x : Fin n) (g : x ∈ seen b w j) :
        (graph (flip i b)).Adj v x ↔ (graph b).Adj v x := by
      have z : x ∈ seen b w r := by
        rw [seen_iff] at g ⊢
        exact ⟨g.1,g.2.trans_le (by omega)⟩
      exact adjacent b i v x (fun e => a (e ▸ z)) (fun e => c (e ▸ z))
    exact or_congr Iff.rfl (exists_congr fun x => and_congr_right (k x))

noncomputable def boundary (r : ℕ) := univ.filter fun i : Pair n =>
  (i.1.1 ∈ layer b w r ∧ i.1.2 ∉ seen b w (r+1)) ∨
  (i.1.2 ∈ layer b w r ∧ i.1.1 ∉ seen b w (r+1))

noncomputable def eligible (w : Fin n) (r : ℕ) (t : ℝ) : Pool n :=
  fun a => if ((layer a w r).card:ℝ) ≤ t then boundary a w r else ∅

theorem free (r : ℕ) (t : ℝ) : Free (eligible w r t) := by
  intro b i m
  have x : i ∈ boundary b w r := by
    unfold eligible at m; split at m
    · exact m
    · simp at m
  have k (y : Fin n) (h : y ∉ seen b w (r+1)) : y ∉ seen b w r := by
    rw [seen_iff] at h ⊢
    exact fun p => h ⟨p.1,p.2.trans_le (by omega)⟩
  have q : i.1.1 ∉ seen b w r ∧ i.1.2 ∉ seen b w r := by
    rcases (mem_filter.mp x).2 with ⟨a,d⟩|⟨a,d⟩
    · exact ⟨(mem_sdiff.mp a).2,k _ d⟩
    · exact ⟨k _ d,(mem_sdiff.mp a).2⟩
  have e := preserve b w i q.1 q.2
  simp only [eligible,boundary,layer,e _ (le_refl _),e r (by omega)]

end Gilbert.ERFrontier
#print axioms Gilbert.ERFrontier.free
