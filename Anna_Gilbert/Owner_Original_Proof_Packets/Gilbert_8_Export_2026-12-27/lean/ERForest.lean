import ERCouple
import ERFrontier
/-! A rooted exploration from an arbitrary seed set. A forest of
at most one edge per new vertex certifies every explored ball. -/
namespace Gilbert.ERForest
open Gilbert.ERLaw Gilbert.ERCouple Gilbert.ERFrontier Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

noncomputable def grow (b : SampleSpace n) (A : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => A
  | r+1 => univ.filter fun y => y ∈ grow b A r ∨ ∃ x ∈ grow b A r, (graph b).Adj y x

lemma inc (b : SampleSpace n) (A : Finset (Fin n)) (r : ℕ) :
    grow b A r ⊆ grow b A (r+1) := by
  intro x h; simp only [grow,mem_filter]; exact ⟨mem_univ _,Or.inl h⟩

lemma one (b : SampleSpace n) (v : Fin n) (r : ℕ) :
    grow b {v} r = seen b v (r+1) := by
  induction r with
  | zero =>
    ext x; simp [grow,seen]
  | succ r h =>
    ext x
    rw [grow,h,mem_filter,expand b v (r+1) x]
    have w : v ∈ seen b v (r+1) := (expand b v r v).mpr (Or.inl rfl)
    have u (m : x ∈ seen b v (r+1)) : x ∈ seen b v (r+1+1) := by
      rw [seen_iff] at m ⊢
      exact ⟨m.1,by omega⟩
    constructor
    · rintro ⟨_,h|h⟩
      · exact (expand _ _ _ _).mp (u h)
      · exact Or.inr h
    · intro j
      refine ⟨mem_univ _,?_⟩
      rcases j with rfl|h
      · exact Or.inl w
      · exact Or.inr h

lemma edge_subset {b c : SampleSpace n} (sub : Below c b) : graph c ≤ graph b := by
  intro x y h
  rcases h with ⟨g,a⟩|⟨g,a⟩
  · exact Or.inl ⟨g,sub _ a⟩
  · exact Or.inr ⟨g,sub _ a⟩

lemma mono {b c : SampleSpace n} {A B : Finset (Fin n)} (sub : graph c ≤ graph b) (s : A ⊆ B)
    (r : ℕ) : grow c A r ⊆ grow b B r := by
  induction r with
  | zero => exact s
  | succ r h =>
    intro x m
    rw [grow,mem_filter] at m ⊢
    refine ⟨mem_univ _,?_⟩
    rcases m.2 with a|⟨y,l,g⟩
    · exact Or.inl (h a)
    · exact Or.inr ⟨y,h l,sub g⟩

lemma edge_choice {b : SampleSpace n} {x y : Fin n} (a : (graph b).Adj x y) :
    ∃ i : Pair n, b i = true ∧ ∀ c : SampleSpace n, c i = true → (graph c).Adj x y := by
  rcases a with ⟨h,m⟩|⟨h,m⟩
  · exact ⟨_,m,fun _ z => Or.inl ⟨h,z⟩⟩
  · exact ⟨_,m,fun _ z => Or.inr ⟨h,z⟩⟩

theorem forest (b : SampleSpace n) (A : Finset (Fin n)) (r : ℕ) :
    ∃ T : Finset (Pair n), T.card ≤ (grow b A r).card ∧ (∀ i∈T, b i = true) ∧
    ∀ c, Below c b → (∀ i∈T, c i = true) → ∀ k ≤ r, grow c A k = grow b A k := by
  induction r with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro c _ _ k m
    rw [show k=0 by omega]; rfl
  | succ r ih =>
    obtain ⟨T,m,on,h⟩ := ih
    let R := grow b A (r+1) \ grow b A r
    have chooseEdge (y : ↥R) :
        ∃ i : Pair n, b i = true ∧ ∀ c : SampleSpace n, c i = true →
          ∃ x ∈ grow b A r, (graph c).Adj y.val x := by
      obtain ⟨l,j⟩ := mem_sdiff.mp y.property
      rw [grow] at l
      obtain ⟨x,k,e⟩ := (mem_filter.mp l).2.resolve_left j
      obtain ⟨i,z,s⟩ := edge_choice e
      exact ⟨i,z,fun c mc => ⟨x,k,s c mc⟩⟩
    choose e a d using chooseEdge
    refine ⟨T ∪ (univ.image e),?_,?_,?_⟩
    · have p : (univ.image e).card ≤ R.card := card_image_le.trans (by simp)
      have l : R.card = (grow b A (r+1)).card - (grow b A r).card :=
        card_sdiff_of_subset (inc b A r)
      have g := card_le_card (inc b A r)
      exact (card_union_le _ _).trans (by omega)
    · intro i l
      rcases mem_union.mp l with u|u
      · exact on _ u
      obtain ⟨y,_,rfl⟩ := mem_image.mp u
      exact a y
    · intro c sub ok k l
      have z := h c sub (fun i v => ok i (mem_union_left _ v))
      by_cases u : k ≤ r
      · exact z _ u
      rw [show k=r+1 by omega]
      refine Subset.antisymm (mono (edge_subset sub) (Subset.refl _) _) ?_
      intro y my
      rw [grow,mem_filter,z r le_rfl]
      refine ⟨mem_univ _,?_⟩
      by_cases o : y ∈ grow b A r
      · exact Or.inl o
      let v : ↥R := ⟨y,mem_sdiff.mpr ⟨my,o⟩⟩
      exact Or.inr (d v c (ok _ (mem_union_right _ (mem_image_of_mem e (mem_univ v)))))

end Gilbert.ERForest
#print axioms Gilbert.ERForest.forest
