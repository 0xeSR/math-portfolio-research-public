import ERCounts
/-! Q6 with three external estimates, all on the original edge bits. -/
namespace Gilbert.ERFinal
open Gilbert.ERLaw Gilbert.ERTransfer Gilbert.ERGeometry Gilbert.ERCounts
open Gilbert.GiantLimit Gilbert.SphereDecay Filter Finset Real
open scoped Classical

theorem from_counts (lam α C : ℝ) (hl : 1 < lam) (ha : 0 < α) (hc : 2 ≤ C)
    (counts : ∀ ε δ : ℝ, 0 < ε → 0 < δ → Raw lam (Counts (log lam) α ε δ))
    (growth : Raw lam (fun n b => ∀ w r,
      ((univ.filter fun v => (graph b).Reachable w v ∧ (graph b).dist w v = r).card:ℝ) ≤
        ((r:ℝ)+1)^2 * lam^r * log n))
    (diam : Raw lam (fun n b => ∀ x y,
      ((graph b).dist x y:ℝ) ≤ C * scale (log lam) n)) :
    ∀ η : ℝ, 0 < η → Whp (law lam) (fun n => Conclusion (scale (log lam) n) η) := by
  let u := log lam
  let γ := α/2
  have hg : 0 < γ := by unfold γ; positivity
  have hu : 0 < u := Real.log_pos hl
  have g1 : Whp (law lam) (fun n s => ∀ w r,
      ((univ.filter fun v => s.G.dist w v = r).card:ℝ) ≤
        ((r:ℝ)+1)^2 * lam^r * log n) := by
    apply ERCounts.push growth
    intro n hn b e w r
    obtain ⟨C,h,_,_⟩ := giant_max b hn
    obtain ⟨f,z⟩ := (show Embeds (giant b) (graph b) by rw [h]; exact embeds C)
    apply le_trans _ (e (f w) r)
    apply Nat.cast_le.mpr
    rw [← card_map (f:=f)]
    apply card_le_card
    intro v m
    obtain ⟨q,k,rfl⟩ := mem_map.mp m
    exact mem_filter.mpr ⟨mem_univ _,(z w q).1,(z w q).2.symm.trans (mem_filter.mp k).2⟩
  have g2 : Whp (law lam) (fun n s => ∀ x y,
      (s.G.dist x y:ℝ) ≤ C * scale (log lam) n) := by
    apply ERCounts.push diam
    intro n hn b e x y
    obtain ⟨D,h,_,_⟩ := giant_max b hn
    obtain ⟨f,z⟩ := (show Embeds (giant b) (graph b) by rw [h]; exact embeds D)
    rw [(z x y).2]; exact e _ _
  apply limit _ hu hg (show 0 < C by linarith)
  intro ε he tiny
  let δ := min γ (ε*γ^2/2)
  have p := effects (show δ ≤ α/2 from min_le_left _ _) (counts ε δ he (by unfold δ; positivity))
  apply whp_mono (together p (together g1 g2))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rintro s ⟨⟨big,pair⟩,grow,diameter⟩
  have pairs : fraction u ε n s ≤ ε*γ^2 :=
    pair.trans (by linarith only [show δ ≤ ε*γ^2/2 from min_le_right _ _])
  change γ*n ≤ (s.N:ℝ) at big
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have m0 : 0 < (s.N:ℝ) := (mul_pos hg n0).trans_le big
  have l0 : 0 ≤ scale u n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hu.le
  have id : u * scale u n = log n := mul_div_cancel₀ _ hu.ne'
  have d : (ERTransfer.radius u ε n : ℝ) ≤ (1+ε)*scale u n :=
    Nat.floor_le (by positivity)
  refine ⟨by rw [id,Real.exp_log n0]; exact big,?_,ERTransfer.radius u ε n,⌊C * scale u n⌋₊,
    far u ε n s / (s.N:ℝ)^2,?_,d,?_,Nat.floor_le (mul_nonneg (by linarith) l0),
    ?_,?_⟩
  · intro w r
    unfold g
    rw [id,mul_comm u (r:ℝ),Real.exp_nat_mul,Real.exp_log (show 0 < lam by linarith)]
    exact grow w r
  · apply (div_le_iff₀ (by positivity)).mpr
    unfold fraction at pairs
    calc
      _ ≤ ε * γ^2 * (n:ℝ)^2 := (div_le_iff₀ (by positivity)).mp pairs
      _ = ε * (γ*n)^2 := by ring
      _ ≤ _ := by gcongr
  · apply Nat.le_floor
    exact d.trans (mul_le_mul_of_nonneg_right (by linarith) l0)
  · exact fun x y => Nat.le_floor (diameter x y)
  · rw [Fintype.card_fin,div_mul_cancel₀ _ (by positivity)]
    rfl

end Gilbert.ERFinal
#print axioms Gilbert.ERFinal.from_counts
