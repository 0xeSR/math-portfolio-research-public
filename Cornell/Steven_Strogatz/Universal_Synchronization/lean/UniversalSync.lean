import Mathlib

/-!
# Which couplings synchronize every network?

`φ : ℝ → ℝ` is an even continuous function of period 1 (the pair potential on the circle ℝ/ℤ).
For a finite graph `G` with positive weights `w` the energy of phases `θ` is
`∑ i, ∑ j, if G.Adj i j then w i j * φ (θ i - θ j) else 0`  (every edge is counted twice).
Theorem `UniversalSync.classification`: every local minimum of the energy on every finite connected
graph is a consensus state if and only if `φ` is strictly concave on the open interval `(0,1)`.
-/

open Finset Filter Topology

namespace UniversalSync

/-- energy of the phases `θ` (each edge is counted twice) -/
noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (φ : ℝ → ℝ) (θ : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then w i j * φ (θ i - θ j) else 0

/-- all phases agree on the circle ℝ/ℤ -/
def Consensus {V : Type*} (θ : V → ℝ) : Prop := ∀ i j, ∃ k : ℤ, θ i - θ j = k

variable {φ : ℝ → ℝ}

lemma per_int (hp : Function.Periodic φ 1) (x : ℝ) (k : ℤ) : φ (x + k) = φ x := by
  have := hp.int_mul k x; simpa using this

/-- strict midpoint inequality away from the integers -/
lemma midpoint_lt (hp : Function.Periodic φ 1) (hs : StrictConcaveOn ℝ (Set.Ioo 0 1) φ)
    {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (x + ε) + φ (x - ε) < 2 * φ x := by
  set y := Int.fract x with hy
  have h0 : 0 < y := lt_of_le_of_ne (Int.fract_nonneg x) (fun h => hx ⌊x⌋ (by
    have := Int.self_sub_floor x; rw [← hy, ← h] at this; linarith))
  have h1 : y < 1 := Int.fract_lt_one x
  have hxy : x = y + ⌊x⌋ := by rw [hy]; exact (Int.fract_add_floor x).symm
  have hm : (0:ℝ) < min y (1 - y) := lt_min h0 (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  have he1 : ε < y := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have he2 : ε < 1 - y := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have he0 := hε.1
  have hA : y + ε ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hB : y - ε ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hAB : y + ε ≠ y - ε := by intro h; linarith
  have key := And.right hs hA hB hAB (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num)
  have e1 : φ (x + ε) = φ (y + ε) := by
    rw [hxy, show y + (⌊x⌋:ℝ) + ε = (y + ε) + (⌊x⌋:ℤ) by ring]; exact per_int hp _ _
  have e2 : φ (x - ε) = φ (y - ε) := by
    rw [hxy, show y + (⌊x⌋:ℝ) - ε = (y - ε) + (⌊x⌋:ℤ) by ring]; exact per_int hp _ _
  have e3 : φ x = φ y := by conv_lhs => rw [hxy]
                            exact per_int hp _ _
  rw [e1, e2, e3]
  simp only [smul_eq_mul] at key
  rw [show (1/2:ℝ) * (y + ε) + 1/2 * (y - ε) = y by ring] at key
  linarith

/-- Sufficiency, with arbitrary natural frequencies `ω`: strict concavity on `(0,1)` forces every
local minimum of the tilted energy (a stable phase-locked state) to be exact consensus. -/
theorem consensus_of_strictConcave_freq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j)
    (hp : Function.Periodic φ 1) (hs : StrictConcaveOn ℝ (Set.Ioo 0 1) φ) (ω : V → ℝ)
    (θ : V → ℝ) (hmin : IsLocalMin (fun t => energy G w φ t - ∑ i, ω i * t i) θ) :
    Consensus θ := by
  classical
  by_contra hcon
  unfold Consensus at hcon
  push_neg at hcon
  obtain ⟨a, b, hab⟩ := hcon
  -- the class of `b`
  let S : V → Prop := fun i => ∃ k : ℤ, θ i - θ b = k
  have hSb : S b := ⟨0, by simp⟩
  have hSa : ¬ S a := fun ⟨k, hk⟩ => hab k hk
  -- a cut edge
  have hcut : ∃ i j, G.Adj i j ∧ S i ∧ ¬ S j := by
    obtain ⟨p⟩ := hG.preconnected b a
    have : ∀ {u v : V} (q : G.Walk u v), S u → ¬ S v → ∃ i j, G.Adj i j ∧ S i ∧ ¬ S j := by
      intro u v q
      induction q with
      | nil => intro h1 h2; exact absurd h1 h2
      | @cons u v w h q ih =>
        intro h1 h2
        by_cases hv : S v
        · exact ih hv h2
        · exact ⟨u, v, h, h1, hv⟩
    exact this p hSb hSa
  obtain ⟨i0, j0, hij0, hi0, hj0⟩ := hcut
  let e : V → ℝ := fun i => if S i then 1 else 0
  -- differences across the cut are not integers
  have hne : ∀ i j, S i → ¬ S j → ∀ k : ℤ, θ i - θ j ≠ k := by
    rintro i j ⟨m, hm⟩ hj k hk
    exact hj ⟨m - k, by push_cast; linarith⟩
  have hterm : ∀ i j, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      φ ((θ i + ε * e i) - (θ j + ε * e j)) + φ ((θ i - ε * e i) - (θ j - ε * e j))
        ≤ 2 * φ (θ i - θ j) ∧
      (S i → ¬ S j → φ ((θ i + ε * e i) - (θ j + ε * e j)) + φ ((θ i - ε * e i) - (θ j - ε * e j))
        < 2 * φ (θ i - θ j)) := by
    intro i j
    by_cases hi : S i <;> by_cases hj : S j
    · refine Eventually.of_forall fun ε => ⟨?_, fun _ h => absurd hj h⟩
      simp only [e, hi, hj, if_true]
      rw [show θ i + ε * 1 - (θ j + ε * 1) = θ i - θ j by ring,
        show θ i - ε * 1 - (θ j - ε * 1) = θ i - θ j by ring]; linarith
    · filter_upwards [midpoint_lt hp hs (hne i j hi hj)] with ε hε
      simp only [e, hi, hj, if_true, if_false]
      rw [show θ i + ε * 1 - (θ j + ε * 0) = (θ i - θ j) + ε by ring,
        show θ i - ε * 1 - (θ j - ε * 0) = (θ i - θ j) - ε by ring]
      exact ⟨hε.le, fun _ _ => hε⟩
    · have hx : ∀ k : ℤ, θ i - θ j ≠ k := fun k hk =>
        hne j i hj hi (-k) (by push_cast; linarith)
      filter_upwards [midpoint_lt hp hs hx] with ε hε
      simp only [e, hi, hj, if_true, if_false]
      rw [show θ i + ε * 0 - (θ j + ε * 1) = (θ i - θ j) - ε by ring,
        show θ i - ε * 0 - (θ j - ε * 1) = (θ i - θ j) + ε by ring]
      exact ⟨by linarith, fun h => h.elim⟩
    · refine Eventually.of_forall fun ε => ⟨?_, fun h => absurd h hi⟩
      simp only [e, hi, hj, if_false]
      rw [show θ i + ε * 0 - (θ j + ε * 0) = θ i - θ j by ring,
        show θ i - ε * 0 - (θ j - ε * 0) = θ i - θ j by ring]; linarith
  have hall := (eventually_all (l := 𝓝[>] (0:ℝ))).2 fun i => (eventually_all).2 fun j => hterm i j
  -- local minimality along both directions
  have hplus : Tendsto (fun ε : ℝ => fun i => θ i + ε * e i) (𝓝[>] 0) (𝓝 θ) := by
    have : Tendsto (fun ε : ℝ => fun i => θ i + ε * e i) (𝓝 0) (𝓝 (fun i => θ i + 0 * e i)) :=
      (continuous_pi fun i => by fun_prop).tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hminus : Tendsto (fun ε : ℝ => fun i => θ i - ε * e i) (𝓝[>] 0) (𝓝 θ) := by
    have : Tendsto (fun ε : ℝ => fun i => θ i - ε * e i) (𝓝 0) (𝓝 (fun i => θ i - 0 * e i)) :=
      (continuous_pi fun i => by fun_prop).tendsto 0
    simp only [zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2, h3⟩ := (hall.and ((hplus.eventually hmin).and (hminus.eventually hmin))).exists
  have hlt : energy G w φ (fun i => θ i + ε * e i) + energy G w φ (fun i => θ i - ε * e i)
      < 2 * energy G w φ θ := by
    unfold energy
    rw [← sum_add_distrib, mul_sum]
    refine sum_lt_sum (fun i _ => ?_) ⟨i0, mem_univ _, ?_⟩
    · rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases h : G.Adj i j
      · simp only [h, if_true]; have := (h1 i j).1; have := hw i j h; nlinarith
      · simp [h]
    · rw [← sum_add_distrib, mul_sum]
      refine sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩
      · by_cases h : G.Adj i0 j
        · simp only [h, if_true]; have := (h1 i0 j).1; have := hw i0 j h; nlinarith
        · simp [h]
      · simp only [hij0, if_true]; have := (h1 i0 j0).2 hi0 hj0; have := hw i0 j0 hij0; nlinarith
  have hlin : ∑ i, ω i * (θ i + ε * e i) + ∑ i, ω i * (θ i - ε * e i) = 2 * ∑ i, ω i * θ i := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
  linarith

/-- Sufficiency: strict concavity on `(0,1)` forces consensus on every connected weighted graph. -/
theorem consensus_of_strictConcave {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j)
    (hp : Function.Periodic φ 1) (hs : StrictConcaveOn ℝ (Set.Ioo 0 1) φ)
    (θ : V → ℝ) (hmin : IsLocalMin (energy G w φ) θ) : Consensus θ :=
  consensus_of_strictConcave_freq G hG w hw hp hs 0 θ (by simpa using hmin)

/-! ### Necessity -/

/-- If `φ` is not strictly concave on `(0,1)`, then after subtracting a linear function it is either
constant on a small interval, or it has a minimum on a small interval that beats both end points. -/
lemma dichotomy (hc : Continuous φ) (h : ¬ StrictConcaveOn ℝ (Set.Ioo 0 1) φ) :
    ∃ a b c x0 : ℝ, 0 < a ∧ a < x0 ∧ x0 < b ∧ b < 1 ∧
      ((∀ x ∈ Set.Icc a b, φ x - c * x = φ x0 - c * x0) ∨
       ((∀ x ∈ Set.Icc a b, φ x0 - c * x0 ≤ φ x - c * x) ∧
          φ x0 - c * x0 < φ a - c * a ∧ φ x0 - c * x0 < φ b - c * b)) := by
  -- two points and a convex combination violating strict concavity
  have : ∃ a b p : ℝ, 0 < a ∧ a < p ∧ p < b ∧ b < 1 ∧
      (b - a) * φ p ≤ (b - p) * φ a + (p - a) * φ b := by
    by_contra hno
    push_neg at hno
    apply h
    refine strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ioo 0 1) ?_
    intro x y z hx hz hxy hyz
    have := hno x z y hx.1 hxy hyz hz.2
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨a, b, p, ha, hap, hpb, hb, hle⟩ := this
  have hba : 0 < b - a := by linarith
  set c := (φ b - φ a) / (b - a) with hcdef
  have hcm : c * (b - a) = φ b - φ a := by rw [hcdef]; field_simp
  have hab' : φ b - c * b = φ a - c * a := by linarith
  have hup : φ p - c * p ≤ φ a - c * a := by
    have : (b - a) * (φ p - c * p) ≤ (b - a) * (φ a - c * a) := by
      have h1 : (b - a) * (c * p) = p * (φ b - φ a) := by rw [← hcm]; ring
      have h2 : (b - a) * (c * a) = a * (φ b - φ a) := by rw [← hcm]; ring
      nlinarith
    exact le_of_mul_le_mul_left this hba
  have hcu : ContinuousOn (fun x => φ x - c * x) (Set.Icc a b) := by fun_prop
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p, ⟨hap.le, hpb.le⟩⟩ hcu
  have hmin' : ∀ x ∈ Set.Icc a b, φ x0 - c * x0 ≤ φ x - c * x := fun x hx => hmin hx
  by_cases hlt : φ x0 - c * x0 < φ a - c * a
  · refine ⟨a, b, c, x0, ha, ?_, ?_, hb, Or.inr ⟨hmin', hlt, by linarith⟩⟩
    · exact lt_of_le_of_ne hx0.1 (by rintro rfl; exact lt_irrefl _ hlt)
    · exact lt_of_le_of_ne hx0.2 (by rintro rfl; linarith)
  · push_neg at hlt
    have hge : ∀ x ∈ Set.Icc a b, φ a - c * a ≤ φ x - c * x := fun x hx => hlt.trans (hmin' x hx)
    have hpe : φ p - c * p = φ a - c * a := le_antisymm hup (hge p ⟨hap.le, hpb.le⟩)
    by_cases hq : ∃ q ∈ Set.Icc a p, φ a - c * a < φ q - c * q
    · by_cases hr : ∃ r ∈ Set.Icc p b, φ a - c * a < φ r - c * r
      · obtain ⟨q, hq1, hq2⟩ := hq
        obtain ⟨r, hr1, hr2⟩ := hr
        refine ⟨q, r, c, p, by linarith [hq1.1], ?_, ?_, by linarith [hr1.2],
          Or.inr ⟨fun x hx => ?_, by linarith, by linarith⟩⟩
        · exact lt_of_le_of_ne hq1.2 (by rintro rfl; linarith)
        · exact lt_of_le_of_ne hr1.1 (by rintro rfl; linarith)
        · rw [hpe]; exact hge x ⟨by linarith [hq1.1, hx.1], by linarith [hr1.2, hx.2]⟩
      · push_neg at hr
        have hall : ∀ x ∈ Set.Icc p b, φ x - c * x = φ a - c * a := fun x hx =>
          le_antisymm (hr x hx) (hge x ⟨by linarith [hx.1], hx.2⟩)
        refine ⟨p, b, c, (p + b) / 2, by linarith, by linarith, by linarith, hb,
          Or.inl fun x hx => ?_⟩
        rw [hall x hx, hall ((p + b) / 2) ⟨by linarith, by linarith⟩]
    · push_neg at hq
      have hall : ∀ x ∈ Set.Icc a p, φ x - c * x = φ a - c * a := fun x hx =>
        le_antisymm (hq x hx) (hge x ⟨hx.1, by linarith [hx.2]⟩)
      refine ⟨a, p, c, (a + p) / 2, ha, by linarith, by linarith, by linarith,
        Or.inl fun x hx => ?_⟩
      rw [hall x hx, hall ((a + p) / 2) ⟨by linarith, by linarith⟩]

/-- A minimizing closed chain of steps, all strictly inside an interval `(a,b) ⊂ (0,1)`. -/
lemma exists_chain (hc : Continuous φ) (h : ¬ StrictConcaveOn ℝ (Set.Ioo 0 1) φ) :
    ∃ (a b : ℝ) (n : ℕ) (q : ℤ) (x : Fin (n + 3) → ℝ), 0 < a ∧ b < 1 ∧
      (∀ i, x i ∈ Set.Ioo a b) ∧ ∑ i, x i = q ∧
      ∀ y : Fin (n + 3) → ℝ, (∀ i, y i ∈ Set.Icc a b) → ∑ i, y i = q →
        ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  obtain ⟨a, b, c, x0, ha, hax, hxb, hb, hcase⟩ := dichotomy hc h
  rcases hcase with hflat | ⟨hmin, hla, hlb⟩
  · -- affine piece: use a rational point
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hax.trans hxb)
    have hd : 0 < r.den := r.den_pos
    obtain ⟨n, hn⟩ : ∃ n, 3 * r.den = n + 3 := ⟨3 * r.den - 3, by omega⟩
    have hrd : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    have hsum : ∑ _i : Fin (n + 3), (r : ℝ) = ((3 * r.num : ℤ) : ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fin, ← hn, nsmul_eq_mul]
      push_cast; rw [← hrd]; ring
    refine ⟨a, b, n, 3 * r.num, fun _ => r, ha, hb, fun _ => ⟨hr1, hr2⟩, hsum, fun y hy hys => ?_⟩
    have e1 : ∀ x ∈ Set.Icc a b, φ x = (φ x0 - c * x0) + c * x := fun x hx => by
      linarith [hflat x hx]
    rw [sum_congr rfl fun i _ => e1 _ (hy i), sum_congr rfl fun i _ => e1 (r:ℝ) ⟨hr1.le, hr2.le⟩]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hys, hsum]
  · set u : ℝ → ℝ := fun x => φ x - c * x with hu
    have hcu : Continuous u := by fun_prop
    -- a neighbourhood of `x0`
    have hev : ∀ᶠ x in 𝓝 x0, (u x < u a ∧ u x < u b) ∧ x ∈ Set.Ioo a b :=
      ((hcu.tendsto x0).eventually_lt_const hla |>.and
        ((hcu.tendsto x0).eventually_lt_const hlb)).and (Ioo_mem_nhds hax hxb)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
    have hm0 : 0 < m := by
      have : (0:ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    obtain ⟨j, k, hk0, hkm, hjk⟩ := Real.exists_int_int_abs_mul_sub_le x0 hm0
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = K := ⟨k.toNat, by omega⟩
    have hK0 : 0 < K := by exact_mod_cast hk0
    obtain ⟨n, hn⟩ : ∃ n, 3 * K = n + 3 := ⟨3 * K - 3, by omega⟩
    set ρ : ℝ := ((3 * j : ℤ) : ℝ) - ((n + 3 : ℕ) : ℝ) * x0 with hρ
    have hρ' : |ρ| < δ := by
      have e : ρ = -3 * ((K:ℤ) * x0 - j) := by rw [hρ, ← hn]; push_cast; ring
      rw [e, abs_mul]
      have h3 : |(-3:ℝ)| = 3 := by norm_num
      rw [h3]
      have hmδ : 3 < δ * (m + 1) := by
        rw [div_lt_iff₀ hδ] at hm; nlinarith
      calc 3 * |((K:ℤ):ℝ) * x0 - j| ≤ 3 * (1 / (m + 1)) := by linarith
        _ < δ := by rw [mul_one_div, div_lt_iff₀ (by positivity)]; exact hmδ
    have hx1 : (u (x0 + ρ) < u a ∧ u (x0 + ρ) < u b) ∧ x0 + ρ ∈ Set.Ioo a b :=
      hball (by rw [Real.dist_eq]; simpa using hρ')
    let y0 : Fin (n + 3) → ℝ := fun i => if i = 0 then x0 + ρ else x0
    have hy0s : ∑ i, y0 i = ((3 * j : ℤ) : ℝ) := by
      have : ∀ i, y0 i = x0 + (if i = 0 then ρ else 0) := fun i => by
        by_cases hi : i = 0 <;> simp [y0, hi]
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_const, sum_ite_eq' univ 0]
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mem_univ, if_true, hρ]; ring
    have hy0m : ∀ i, y0 i ∈ Set.Icc a b := fun i => by
      by_cases hi : i = 0
      · simp only [y0, hi, if_true]; exact ⟨hx1.2.1.le, hx1.2.2.le⟩
      · simp only [y0, hi, if_false]; exact ⟨hax.le, hxb.le⟩
    -- the compact set of closed chains
    let C : Set (Fin (n + 3) → ℝ) :=
      (Set.univ.pi fun _ => Set.Icc a b) ∩ {y | ∑ i, y i = ((3 * j : ℤ) : ℝ)}
    have hCc : IsCompact C := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
    have hFc : ContinuousOn (fun y : Fin (n + 3) → ℝ => ∑ i, φ (y i)) C :=
      (continuous_finsetSum _ fun i _ => hc.comp (continuous_apply i)).continuousOn
    obtain ⟨z, hzC, hzmin⟩ := hCc.exists_isMinOn ⟨y0, fun i _ => hy0m i, hy0s⟩ hFc
    have hzm : ∀ i, z i ∈ Set.Icc a b := fun i => hzC.1 i (Set.mem_univ i)
    have hzs : ∑ i, z i = ((3 * j : ℤ) : ℝ) := hzC.2
    have hle : ∑ i, φ (z i) ≤ ∑ i, φ (y0 i) := hzmin (show y0 ∈ C from ⟨fun i _ => hy0m i, hy0s⟩)
    have hsu : ∀ y : Fin (n + 3) → ℝ, ∑ i, y i = ((3 * j : ℤ) : ℝ) →
        ∑ i, (u (y i) - u x0) = ∑ i, φ (y i) - c * ((3 * j : ℤ) : ℝ) - ((n + 3 : ℕ) : ℝ) * u x0 := by
      intro y hy
      simp only [hu]
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hy, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hy0u : ∑ i, (u (y0 i) - u x0) = u (x0 + ρ) - u x0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 3))]
      · simp [y0]
      · intro i _ hi; simp [y0, hi]
      · intro h; exact absurd (mem_univ _) h
    have hbd : ∀ i, u (z i) - u x0 ≤ u (x0 + ρ) - u x0 := fun i => by
      have h1 : u (z i) - u x0 ≤ ∑ i, (u (z i) - u x0) :=
        single_le_sum (f := fun i => u (z i) - u x0)
          (fun l _ => sub_nonneg.2 (hmin (z l) (hzm l))) (mem_univ i)
      have h2 := hsu z hzs
      have h3 := hsu y0 hy0s
      linarith
    refine ⟨a, b, n, 3 * j, z, ha, hb, fun i => ⟨?_, ?_⟩, hzs, fun y hy hys =>
      hzmin (show y ∈ C from ⟨fun i _ => hy i, hys⟩)⟩
    · exact lt_of_le_of_ne (hzm i).1 (fun h => by have := hbd i; rw [← h] at this; linarith [hx1.1.1])
    · exact lt_of_le_of_ne (hzm i).2 (fun h => by have := hbd i; rw [h] at this; linarith [hx1.1.2])

/-- energy of a ring with unit weights -/
lemma energy_ring (he : ∀ x, φ (-x) = φ x) (n : ℕ) (θ : Fin (n + 3) → ℝ) :
    energy (SimpleGraph.cycleGraph (n + 3)) (fun _ _ => 1) φ θ
      = 2 * ∑ i, φ (θ (i + 1) - θ i) := by
  have h2 : ∀ i : Fin (n + 3), i - 1 ≠ i + 1 := by
    intro i h
    have h' : (1 : Fin (n + 3)) + 1 = 0 := by
      have : i - 1 + 1 = i + 1 + 1 := by rw [h]
      rw [sub_add_cancel, add_assoc] at this
      exact (left_eq_add.1 this)
    have := congrArg Fin.val h'
    rw [Fin.val_add] at this
    simp only [Fin.val_one, Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hrow : ∀ i : Fin (n + 3), (∑ j, if (SimpleGraph.cycleGraph (n + 3)).Adj i j then
      (1:ℝ) * φ (θ i - θ j) else 0) = φ (θ i - θ (i - 1)) + φ (θ (i + 1) - θ i) := by
    intro i
    rw [← sum_filter]
    have : univ.filter (fun j => (SimpleGraph.cycleGraph (n + 3)).Adj i j) = {i - 1, i + 1} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine (SimpleGraph.cycleGraph_adj (n := n + 1)).trans ?_
      constructor
      · rintro (h | h)
        · left; rw [← h]; abel
        · right; rw [← h]; abel
      · rintro (h | h)
        · left; rw [h]; abel
        · right; rw [h]; abel
    rw [this, sum_pair (h2 i), one_mul, one_mul, ← he (θ i - θ (i + 1)), neg_sub]
  unfold energy
  rw [sum_congr rfl fun i _ => hrow i, sum_add_distrib]
  have : ∑ i : Fin (n + 3), φ (θ i - θ (i - 1)) = ∑ i, φ (θ (i + 1) - θ i) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 3))) fun i => φ (θ i - θ (i - 1))]
    simp
  rw [this]; ring

/-- Necessity: if `φ` is not strictly concave on `(0,1)`, some ring (unit weights) has a local
minimum that is not consensus. -/
theorem ring_of_not_strictConcave (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (he : ∀ x, φ (-x) = φ x) (h : ¬ StrictConcaveOn ℝ (Set.Ioo 0 1) φ) :
    ∃ (n : ℕ) (θ : Fin (n + 3) → ℝ),
      IsLocalMin (energy (SimpleGraph.cycleGraph (n + 3)) (fun _ _ => 1) φ) θ ∧ ¬ Consensus θ := by
  obtain ⟨a, b, n, q, x, ha, hb, hx, hxs, hmin⟩ := exists_chain hc h
  let X : ℕ → ℝ := fun k => if hk : k < n + 3 then x ⟨k, hk⟩ else 0
  let θ : Fin (n + 3) → ℝ := fun i => ∑ k ∈ range i.val, X k
  let D : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ := fun t i =>
    t (i + 1) - t i + if i = Fin.last (n + 2) then (q : ℝ) else 0
  have hXs : ∑ k ∈ range (n + 3), X k = q := by
    rw [← hxs, Finset.sum_range]
    exact sum_congr rfl fun i _ => by simp [X]
  have hDθ : ∀ i, D θ i = x i := by
    intro i
    by_cases hi : i = Fin.last (n + 2)
    · subst hi
      have e1 : (Fin.last (n + 2) + 1 : Fin (n + 3)) = 0 := Fin.last_add_one _
      simp only [D, e1, if_true]
      have e2 : θ 0 = 0 := by simp [θ]
      have e3 : θ (Fin.last (n + 2)) + X (n + 2) = q := by
        rw [← hXs, sum_range_succ]; simp [θ]
      have e4 : X (n + 2) = x (Fin.last (n + 2)) := by
        simp only [X, show n + 2 < n + 3 by omega, dif_pos]; rfl
      rw [e2, ← e4]; linarith
    · have hv : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
      simp only [D, hi, if_false, add_zero, θ, hv, sum_range_succ]
      simp [X]
  have hDsum : ∀ t, ∑ i, D t i = q := by
    intro t
    simp only [D]
    rw [sum_add_distrib, sum_sub_distrib]
    have : ∑ i : Fin (n + 3), t (i + 1) = ∑ i, t i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 3))) t
    rw [this]; simp
  have hφD : ∀ t i, φ (t (i + 1) - t i) = φ (D t i) := by
    intro t i
    by_cases hi : i = Fin.last (n + 2)
    · simp only [D, hi, if_true]; exact (per_int hp _ q).symm
    · simp [D, hi]
  refine ⟨n, θ, ?_, ?_⟩
  · have hD : ∀ᶠ t in 𝓝 θ, ∀ i, D t i ∈ Set.Icc a b := by
      refine eventually_all.2 fun i => ?_
      have hcD : Continuous fun t : Fin (n + 3) → ℝ => D t i := by simp only [D]; fun_prop
      have h1 : D θ i ∈ Set.Ioo a b := by rw [hDθ i]; exact hx i
      filter_upwards [hcD.continuousAt.eventually (isOpen_Ioo.mem_nhds h1)] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    filter_upwards [hD] with t ht
    rw [energy_ring he, energy_ring he]
    have := hmin (D t) ht (hDsum t)
    simp only [hφD, hDθ]
    linarith
  · intro hcon
    obtain ⟨k, hk⟩ := hcon (0 + 1) 0
    have h0 : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1 := hDθ 0
    simp only [D, h0, if_false, add_zero] at h1
    have h2 := hx 0
    rw [← h1, hk] at h2
    have h3 : (0:ℝ) < k := lt_trans ha h2.1
    have h4 : (k:ℝ) < 1 := lt_trans h2.2 hb
    have h5 : 0 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega

/-- **Classification.**  For an even, continuous, 1-periodic potential `φ` the following are
equivalent: `φ` is strictly concave on `(0,1)`; and on every finite connected graph with arbitrary
positive weights, every local minimum of the energy is a consensus state. -/
theorem classification (hc : Continuous φ) (hp : Function.Periodic φ 1) (he : ∀ x, φ (-x) = φ x) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) φ ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        ∀ w : Fin n → Fin n → ℝ, (∀ i j, G.Adj i j → 0 < w i j) →
          ∀ θ : Fin n → ℝ, IsLocalMin (energy G w φ) θ → Consensus θ := by
  constructor
  · intro hs n G _ hG w hw θ hθ
    exact consensus_of_strictConcave G hG w hw hp hs θ hθ
  · intro h
    by_contra hns
    obtain ⟨n, θ, h1, h2⟩ := ring_of_not_strictConcave hc hp he hns
    exact h2 (h (n + 3) (SimpleGraph.cycleGraph (n + 3)) SimpleGraph.cycleGraph_connected
      (fun _ _ => 1) (fun _ _ _ => one_pos) θ h1)

/-- The same with rings of unit weight only: rings already decide everything. -/
theorem classification_rings (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (he : ∀ x, φ (-x) = φ x) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) φ ↔
      ∀ (n : ℕ) (θ : Fin (n + 3) → ℝ),
        IsLocalMin (energy (SimpleGraph.cycleGraph (n + 3)) (fun _ _ => 1) φ) θ → Consensus θ := by
  constructor
  · intro hs n θ hθ
    exact consensus_of_strictConcave _ SimpleGraph.cycleGraph_connected _
      (fun _ _ _ => one_pos) hp hs θ hθ
  · intro h
    by_contra hns
    obtain ⟨n, θ, h1, h2⟩ := ring_of_not_strictConcave hc hp he hns
    exact h2 (h n θ h1)

end UniversalSync

#print axioms UniversalSync.classification
#print axioms UniversalSync.classification_rings
#print axioms UniversalSync.consensus_of_strictConcave_freq
