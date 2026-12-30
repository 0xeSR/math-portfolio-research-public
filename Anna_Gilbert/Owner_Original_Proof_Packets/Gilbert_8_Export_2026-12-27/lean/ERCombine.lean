import ERSlowRoots
/-! Translate root counts into bounds for the proportion of distant
ordered pairs in the actual largest component. -/
namespace Gilbert.ERCombine
open Gilbert.ERLaw Gilbert.ERGeometry Gilbert.ERScale Gilbert.ERTravel
open Gilbert.ERSlowRoots Gilbert.ERCounts Gilbert.ERMeet Gilbert.GiantLimit
open Gilbert.ERTransfer Finset Filter Real
open scoped Classical Topology
variable {lam : ℝ} {n : ℕ}

lemma both {P Q : ∀ n, SampleSpace n → Prop} (a : Raw lam P) (b : Raw lam Q) :
    Raw lam (fun n u => P n u ∧ Q n u) := by
  intro ξ t
  filter_upwards [a (ξ/2) (by positivity),b (ξ/2) (by positivity)] with m h k
  refine lt_of_le_of_lt ?_ (show _ < ξ from (add_lt_add h k).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  have z := ERLaw.nn lam u
  split_ifs <;> first | linarith | tauto

lemma pass {P : ∀ n, SampleSpace n → Prop} {Q : ℕ → Sample → Prop} (a : Raw lam P)
    (e : ∀ᶠ n in atTop, ∀ b, P n b → Q n (giant b)) :
    Whp (law lam) Q := by
  refine ERCounts.push (E:=fun n b => Q n (giant b)) ?_ (fun _ _ _ t => t)
  intro ξ t
  filter_upwards [a ξ t,e] with m h k
  apply lt_of_le_of_lt _ h
  apply sum_le_sum
  intro b _
  have z := ERLaw.nn lam b
  have g := k b
  split_ifs <;> first | linarith | tauto

lemma pairs {S : Stage lam} {γ ε : ℝ} {D : ℕ} {b : SampleSpace n}
    (p : 0 ≤ ε) (size : γ*n ≤ ((giant b).N:ℝ))
    (few : ((bad S b).card:ℝ) ≤ ε*γ/2*n) (meet : Meeting n b)
    (r : Ready S γ n) (d : 2*steps S n+1 ≤ D) :
    ((univ.filter (fun z : Fin (giant b).N × Fin (giant b).N =>
      D < (giant b).G.dist z.1 z.2)).card:ℝ) ≤ ε*((giant b).N:ℝ)^2 := by
  obtain ⟨C,h,_,_⟩ := giant_max b (by exact_mod_cast r.npos)
  obtain ⟨e,z⟩ := (show Embeds (giant b) (graph b) by rw [h]; exact embeds C)
  let A := univ.filter (fun x => ¬ good S b (e x))
  have sub : A.map e ⊆ bad S b := by
    intro i k
    obtain ⟨j,t,rfl⟩ := mem_map.mp k
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩
  have l := card_le_card sub
  rw [card_map] at l
  let U := (univ : Finset (Fin (giant b).N))
  let B := univ.filter (fun q : Fin (giant b).N × Fin (giant b).N => D < (giant b).G.dist q.1 q.2)
  have k : B ⊆ A ×ˢ U ∪ U ×ˢ A := by
    rintro ⟨x,y⟩ m
    by_cases u : good S b (e x)
    · have v : ¬good S b (e y) := fun v =>
        (mem_filter.mp m).2.not_ge ((travel S b r size meet e z x y u v).trans d)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,v⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,mem_univ _⟩)
  have t := (card_le_card k).trans (card_union_le _ _)
  simp only [card_product,U,card_univ,Fintype.card_fin] at t
  have y : (A.card:ℝ) ≤ ε*γ/2*n := (show (A.card:ℝ) ≤ (bad S b).card by exact_mod_cast l).trans few
  have a : 2*(A.card:ℝ) ≤ ε*(giant b).N := by
    linarith only [y,mul_le_mul_of_nonneg_left size p]
  change (B.card:ℝ) ≤ _
  refine le_trans (show (B.card:ℝ) ≤ A.card*((giant b).N:ℝ)+(giant b).N*(A.card:ℝ) by
    exact_mod_cast t) ?_
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (giant b).N)]

end Gilbert.ERCombine
#print axioms Gilbert.ERCombine.pairs
