import ERCombine
/-! Full probability theorem for every fixed lambda above one. No
component-size, pair-count, growth or diameter hypothesis is assumed. -/
namespace Gilbert.ERComplete
open Gilbert.ERLaw Gilbert.ERGeometry Gilbert.ERScale Gilbert.ERTravel
open Gilbert.ERSlowRoots Gilbert.ERCounts Gilbert.ERMeet Gilbert.GiantLimit
open Gilbert.ERTransfer Gilbert.ERCombine Gilbert.SphereDecay Finset Filter Real
open scoped Classical Topology

lemma heights (lam : ℝ) (a : 1 < lam) :
    Whp (law lam) (fun n s => ∀ w r,
      ((univ.filter fun v => s.G.dist w v = r).card:ℝ) ≤
        ((r:ℝ)+1)^2*lam^r*log n) := by
  apply ERCounts.push (ERGrowth.whp lam a)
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

lemma diam {lam γ : ℝ} (a : 1 < lam) (hg : 0 < γ)
    (big : Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ))) :
    ∃ C : ℝ, 2 ≤ C ∧ Whp (law lam) (fun n s => ∀ x y,
      (s.G.dist x y:ℝ) ≤ C * scale (log lam) n) := by
  obtain ⟨S,u⟩ := uniform a
  let C := max 2 ((2*S.z+1)*log lam)
  have lp := log_pos a
  refine ⟨C,le_max_left _ _,?_⟩
  let D (n : ℕ) (s : Sample) := ∀ x y, (s.G.dist x y:ℝ) ≤ C * scale (log lam) n
  have event : Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ) → D n s) := by
    apply ERCombine.pass (both (meeting lam a) (ERSlowRoots.all S u))
    filter_upwards [ERReady.eventual S hg] with n t
    rintro b ⟨m,f⟩ l x y
    obtain ⟨B,h,_,_⟩ := giant_max b (by exact_mod_cast t.npos)
    obtain ⟨e,z⟩ := (show Embeds (giant b) (graph b) by rw [h]; exact embeds B)
    have k := travel S b t l m e z x y (f _) (f _)
    have nn : 0 ≤ log n := zero_le_one.trans t.log1
    have g : (steps S n:ℝ) ≤ S.z * log n := Nat.floor_le (mul_nonneg S.zp.le nn)
    have d : 0 ≤ scale (log lam) n := div_nonneg nn lp.le
    refine le_trans (show ((giant b).G.dist x y:ℝ) ≤ 2*(steps S n:ℝ)+1 by exact_mod_cast k) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (2:ℝ) ((2*S.z+1)*log lam)) d)
    rw [mul_assoc,show log lam * scale (log lam) n = log n from mul_div_cancel₀ _ lp.ne']
    linarith only [g,t.log1]
  exact whp_mono (together big event) (Eventually.of_forall fun _ _ h => h.2 h.1)

lemma far_pairs {lam γ ε : ℝ} (a : 1 < lam) (hg : 0 < γ)
    (big : Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ))) (he : 0 < ε) :
    Whp (law lam) (fun n s => far (log lam) ε n s ≤ ε*(s.N:ℝ)^2) := by
  let u := log lam
  have hu : 0 < u := log_pos a
  let z := (1+ε/2)/(2*u)
  have eq : z * u = (1+ε/2)/2 := by unfold z; field_simp
  obtain ⟨S,v⟩ := typical a z (by unfold z; positivity) (by linarith)
  let D := fun n (s : Sample) => far (log lam) ε n s ≤ ε*(s.N:ℝ)^2
  have event : Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ) → D n s) := by
    apply ERCombine.pass (both (meeting lam a) (few S (δ:=ε*γ/2) (by positivity)))
    have l := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (show 0 < ε/2 by positivity)
    filter_upwards [ERReady.eventual S hg,l.eventually (eventually_ge_atTop u)] with n t m
    rintro b ⟨p,q⟩ r
    apply ERCombine.pairs he.le r q p t
    apply Nat.le_floor
    change u ≤ ε/2 * log n at m
    have g : (steps S n:ℝ) ≤ S.z * log n :=
      Nat.floor_le (mul_nonneg S.zp.le (zero_le_one.trans t.log1))
    rw [v] at g
    change (↑(2*steps S n+1):ℝ) ≤ (1+ε)*(log n/u)
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right g hu.le,congrArg (fun x : ℝ => x*log n) eq,m]
  exact whp_mono (together big event) (Eventually.of_forall fun _ _ h => h.2 h.1)

theorem sparse (lam : ℝ) (hl : 1 < lam) :
    ∀ η : ℝ, 0 < η → Whp (law lam) (fun n => Conclusion (scale (log lam) n) η) := by
  obtain ⟨γ,hg,size⟩ := ERLarge.linear hl
  obtain ⟨C,hc,diameter⟩ := diam hl hg size
  let u := log lam
  have hu : 0 < u := log_pos hl
  apply limit _ hu hg (show 0 < C by linarith)
  intro ε he tiny
  have pairs := far_pairs hl hg size he
  apply whp_mono (together size (together (heights lam hl) (together diameter pairs)))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rintro s ⟨big,grow,bound,p⟩
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have m0 : 0 < (s.N:ℝ) := (mul_pos hg n0).trans_le big
  have l0 : 0 ≤ scale u n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hu.le
  have id : u * scale u n = log n := mul_div_cancel₀ _ hu.ne'
  have d : (ERTransfer.radius u ε n : ℝ) ≤ (1+ε)*scale u n :=
    Nat.floor_le (by positivity)
  refine ⟨by rw [id,Real.exp_log n0]; exact big,?_,ERTransfer.radius u ε n,⌊C * scale u n⌋₊,
    far u ε n s / (s.N:ℝ)^2,(div_le_iff₀ (by positivity)).mpr p,d,?_,
    Nat.floor_le (mul_nonneg (by linarith) l0),?_,?_⟩
  · intro w r
    unfold g
    rw [id,mul_comm u (r:ℝ),Real.exp_nat_mul,Real.exp_log (show 0 < lam by linarith)]
    exact grow w r
  · apply Nat.le_floor
    exact d.trans (mul_le_mul_of_nonneg_right (by linarith) l0)
  · exact fun x y => Nat.le_floor (bound x y)
  · rw [Fintype.card_fin,div_mul_cancel₀ _ (by positivity)]
    rfl

end Gilbert.ERComplete
#print axioms Gilbert.ERComplete.sparse
