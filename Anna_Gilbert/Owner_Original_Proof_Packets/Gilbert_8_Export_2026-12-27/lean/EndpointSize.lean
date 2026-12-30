import MergeIntervals
/-! Integer endpoints and their magnitude. The unused numeric upper
coordinate of a ray is initialized to zero. -/
namespace Gilbert.EndpointSize
open Gilbert.MergeIntervals Gilbert.IntervalExistence Finset
open scoped Classical

def Cell (n : ℕ) (x : ℝ) := (∃ a : ℤ, x = a) ∧ |x| ≤ n
def Small (n : ℕ) (I : Band) := Cell n I.l ∧ Cell n I.u
variable {n m : ℕ} {x y : ℝ} {I J : Band}

lemma zero (n : ℕ) : Cell n 0 := ⟨⟨0,by simp⟩,by simp⟩
lemma nat (n : ℕ) : Cell n n := ⟨⟨n,by simp⟩,by simp⟩

lemma mono (a : Cell n x) (b : n ≤ m) : Cell m x :=
  ⟨a.1,a.2.trans (by exact_mod_cast b)⟩

lemma max_size (a : Cell n x) (b : Cell n y) : Cell n (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma min_size (a : Cell n x) (b : Cell n y) : Cell n (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

lemma plus (a : Cell n x) (b : Cell m y) : Cell (n+m) (x+y) := by
  obtain ⟨⟨i,rfl⟩,u⟩ := a
  obtain ⟨⟨j,rfl⟩,v⟩ := b
  exact ⟨⟨i+j,by simp⟩,by rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add u v)⟩

lemma minus (a : Cell n x) (b : Cell m y) : Cell (n+m) (x-y) := by
  rw [sub_eq_add_neg]
  obtain ⟨⟨j,rfl⟩,v⟩ := b
  exact plus a ⟨⟨-j,by simp⟩,by rwa [abs_neg]⟩

theorem series (a : Small n I) (b : Small m J) : Small (n+m) (star I J) := by
  refine ⟨max_size (zero _) (max_size ?_ ?_),plus a.2 b.2⟩
  · split
    · exact zero _
    · exact minus a.1 b.2
  · split
    · exact zero _
    · rw [Nat.add_comm]; exact minus b.1 a.2

noncomputable def meet (I J : Band) : Band :=
  ⟨max I.l J.l,if I.ray then J.u else if J.ray then I.u else min I.u J.u,
    I.ray ∧ J.ray,I.pos.trans (le_max_left _ _)⟩

lemma meet_iff (t : ℝ) : Mem (meet I J) t ↔ Mem I t ∧ Mem J t := by
  by_cases i : I.ray <;> by_cases j : J.ray <;> simp [meet,Mem,i,j] <;> tauto

theorem parallel (a : Small n I) (b : Small m J) : Small (n+m) (meet I J) := by
  have i := mono a.2 (show n ≤ n+m by omega)
  have j := mono b.2 (show m ≤ n+m by omega)
  refine ⟨max_size (mono a.1 (by omega)) (mono b.1 (by omega)),?_⟩
  dsimp only [meet]
  split_ifs
  · exact j
  · exact i
  · exact min_size i j

theorem normalization {A B : Family} {k : ℕ} (s : Steps A B k) (h : ∀ i ∈ A, Small n i) :
    ∀ i ∈ B, Small n i := by
  induction s with
  | endAt => exact h
  | @step A B I J k i j _ _ _ ih =>
    apply ih
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact ⟨min_size (h I i).1 (h J j).1,max_size (h I i).2 (h J j).2⟩
    · exact h _ (mem_of_mem_erase (mem_of_mem_erase m))

end Gilbert.EndpointSize
#print axioms Gilbert.EndpointSize.series
#print axioms Gilbert.EndpointSize.parallel
#print axioms Gilbert.EndpointSize.normalization
