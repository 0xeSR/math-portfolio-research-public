import Boundary

/-! Counting profiles from short additive descriptions and the joint
segment extremum argument. Only the number of labels matters. -/
namespace Gilbert.OffsetCount

abbrev Word (A : Type*) := Fin 50 → A
abbrev Center (A L : Type*) := Word A ⊕ (Bool × L × Word A × Word A)
abbrev Delta (A L : Type*) := Center A L × Word A × Word A

variable {A L : Type*}
noncomputable def value (v : A → ℝ) (s : Word A) := ∑ k, v (s k)

noncomputable def center (v : A → ℝ) (extremum : L → Word A → Word A → ℝ) :
    Center A L → ℝ
  | .inl s => value v s
  | .inr (sign,l,h,x) =>
    let sum := value v x + extremum l h x
    if sign then sum else -sum

noncomputable def diff (v : A → ℝ) (extremum : L → Word A → Word A → ℝ)
    (c : Delta A L) := center v extremum c.1 + value v c.2.1 - value v c.2.2

/-- The extremal value, when it exists, is determined uniquely by its
admissible family and the direction of optimization. -/
def Best (maximize : Bool) (S : Set ℝ) (x : ℝ) :=
  x ∈ S ∧ ∀ y ∈ S, if maximize then y ≤ x else x ≤ y

theorem best_unique {maximize : Bool} {S : Set ℝ} {x y : ℝ}
    (hx : Best maximize S x) (hy : Best maximize S y) : x = y := by
  have p := hx.2 _ hy.1
  have q := hy.2 _ hx.1
  cases maximize
  · exact le_antisymm p q
  · exact le_antisymm q p

theorem best_function (family : L → Word A → Word A → Set ℝ) (mode : L → Bool) :
    ∃ f : L → Word A → Word A → ℝ, ∀ l h x t,
      Best (mode l) (family l h x) t → f l h x = t := by
  classical
  have ex : ∀ l h x, ∃ u, ∀ t, Best (mode l) (family l h x) t → u = t := by
    intro l h x
    by_cases b : ∃ t, Best (mode l) (family l h x) t
    · obtain ⟨t,ht⟩ := b
      exact ⟨t,fun _ hu => best_unique ht hu⟩
    · exact ⟨0,fun t ht => (b ⟨t,ht⟩).elim⟩
  choose f hf using ex
  exact ⟨f,hf⟩

theorem profile_count [Fintype A] [Fintype L]
    (P : Finset (Fin 6 → ℝ)) (v : A → ℝ) (extremum : L → Word A → Word A → ℝ)
    (anti : ∀ p ∈ P, ∀ q ∈ P, (∀ i, p i ≤ q i) → p = q)
    (descr : ∀ p ∈ P, ∃ long : Fin 6 → Prop,
        (∀ i, ¬long i → ∃ x, p i = value v x) ∧
        (∀ i j, long i → long j → ∃ d, p i - p j = diff v extremum d)) :
    let s := Fintype.card A ^ 50
    P.card ≤ (s + (s + 2 * (Fintype.card L * (s * s))) * (s * s)) ^ 6 := by
  classical
  have h : ∀ p ∈ P, ∃ (s : Fin 6 → Word A ⊕ Delta A L) (z : ℝ),
      ∀ i, p i = Gilbert.Boundary.decode (value v) (diff v extremum) z (s i) := by
    intro p hp
    obtain ⟨long,short,pair⟩ := descr p hp
    by_cases b : ∃ j, long j
    · obtain ⟨j,hj⟩ := b
      have code : ∀ i, ∃ r : Word A ⊕ Delta A L,
          p i = Gilbert.Boundary.decode (value v) (diff v extremum) (p j) r := by
        intro i
        by_cases hi : long i
        · obtain ⟨d,hd⟩ := pair i j hi hj
          refine ⟨.inr d,?_⟩
          change p i = p j + diff v extremum d
          linarith
        · obtain ⟨x,hx⟩ := short i hi
          exact ⟨.inl x,hx⟩
      choose s hs using code
      exact ⟨s,p j,hs⟩
    · choose x hx using fun i => short i (fun hi => b ⟨i,hi⟩)
      exact ⟨fun i => .inl (x i),0,hx⟩
  have b := Gilbert.Boundary.group_bound P (value v) (diff v extremum) anti h
  simpa [Word,Delta,Center,Fintype.card_fun] using b

end Gilbert.OffsetCount
#print axioms Gilbert.OffsetCount.best_function
#print axioms Gilbert.OffsetCount.profile_count
