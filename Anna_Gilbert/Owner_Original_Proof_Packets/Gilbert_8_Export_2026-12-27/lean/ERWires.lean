import ERTrials
/-! Edge bits between disjoint sets and the probability of no edge
between two frontier layers. -/
namespace Gilbert.ERWires
open Gilbert.ERLaw Gilbert.ERBits Gilbert.ERTilt Gilbert.ERFrontier Gilbert.ERTrials
open Finset SimpleGraph Real
open scoped Classical

variable {n : ℕ}
def wires (U V : Finset (Fin n)) :=
  univ.filter fun i : Pair n =>
    (i.1.1 ∈ U ∧ i.1.2 ∈ V) ∨ (i.1.2 ∈ U ∧ i.1.1 ∈ V)

lemma many (U V : Finset (Fin n)) (h : Disjoint U V) : U.card*V.card ≤ (wires U V).card := by
  have k : U ×ˢ V ⊆ (wires U V).image (order U) := by
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    have g : y ∉ U := fun r => disjoint_left.mp h r b
    have ne : x ≠ y := fun r => g (r ▸ a)
    rcases lt_or_gt_of_ne ne with z|z
    · exact mem_image.mpr ⟨⟨(x,y),z⟩,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨a,b⟩⟩,by simp [order,a]⟩
    · exact mem_image.mpr ⟨⟨(y,x),z⟩,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨a,b⟩⟩,by simp [order,g]⟩
  rw [← card_product]; exact (card_le_card k).trans card_image_le

lemma missing (b : SampleSpace n) (U V : Finset (Fin n))
    (h : ∀ x ∈ U, ∀ y ∈ V, ¬ (graph b).Adj x y) : ∀ i ∈ wires U V, b i = false := by
  rintro ⟨⟨x,y⟩,t⟩ m
  apply Bool.eq_false_iff.mpr
  intro g
  have k : (graph b).Adj x y := (adj_bit _ t).mpr g
  rcases (mem_filter.mp m).2 with ⟨a,c⟩|⟨a,c⟩
  · exact h x a y c k
  · exact h y a x c k.symm

variable (x y : Fin n) (r t : ℕ)
noncomputable def exposed : Pool n := fun b =>
  if Disjoint (seen b x (r+1)) (seen b y (t+1)) then
    wires (layer b x r) (layer b y t) else ∅

theorem untouched : Free (exposed x y r t) := by
  intro b i h
  unfold exposed at h
  split at h
  · rename_i d
    have m : (i.1.1 ∈ layer b x r ∧ i.1.2 ∈ layer b y t) ∨
        (i.1.2 ∈ layer b x r ∧ i.1.1 ∈ layer b y t) := (mem_filter.mp h).2
    have z (v : Fin n) (k : v ∈ layer b x r ∨ v ∈ layer b y t) :
        v ∉ seen b x r ∧ v ∉ seen b y t := by
      have c (w : Fin n) (l : ℕ) (p : v ∈ seen b w l) : v ∈ seen b w (l+1) := by
        rw [seen_iff] at p ⊢
        exact ⟨p.1,p.2.trans_le (by omega)⟩
      rcases k with k|k
      · obtain ⟨a,a'⟩ := mem_sdiff.mp k
        exact ⟨a',fun p => disjoint_left.mp d a (c _ _ p)⟩
      · obtain ⟨a,a'⟩ := mem_sdiff.mp k
        exact ⟨fun p => disjoint_left.mp d (c _ _ p) a,a'⟩
    have a := z i.1.1 (by tauto)
    have c := z i.1.2 (by tauto)
    have l := preserve b x i a.1 c.1
    have u := preserve b y i a.2 c.2
    simp only [exposed,layer,l _ (le_refl _),l r (by omega),u _ (le_refl _),u t (by omega)]
  · simp at h

def apart (d : ℝ) (b : SampleSpace n) :=
  Disjoint (seen b x (r+1)) (seen b y (t+1)) ∧
  d ≤ ((layer b x r).card:ℝ)*(layer b y t).card ∧
  ∀ u ∈ layer b x r, ∀ v ∈ layer b y t, ¬ (graph b).Adj u v

theorem disconnected (lam d : ℝ) :
    risk lam (apart x y r t d) ≤ exp (-(d * (prob lam n*(1-exp (-1))))) := by
  apply ERTilt.tail lam (-1) _ _ (untouched x y r t)
  intro b h
  obtain ⟨a,k,m⟩ := h
  let U := layer b x r
  let V := layer b y t
  have z : Disjoint U V := disjoint_left.mpr fun _ p q =>
    disjoint_left.mp a (mem_sdiff.mp p).1 (mem_sdiff.mp q).1
  have j : successes b (wires U V) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i mi
    obtain ⟨p,q⟩ := mem_filter.mp mi
    rw [missing b U V m i p] at q
    contradiction
  have c : d ≤ ((wires U V).card:ℝ) := k.trans (by exact_mod_cast many U V z)
  have f : 0 ≤ prob lam n := le_min zero_le_one (le_max_left _ _)
  have g := mul_le_mul_of_nonneg_right c (mul_nonneg f
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0))))
  rw [exposed,if_pos a,j,card_empty,Nat.cast_zero]
  change _ ≤ 0 * (-1) - ((wires U V).card:ℝ) * _
  linarith only [g]

end Gilbert.ERWires
#print axioms Gilbert.ERWires.disconnected
