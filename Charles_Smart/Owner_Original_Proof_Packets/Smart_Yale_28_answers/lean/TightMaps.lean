import Mathlib

/-! # Tight maps (Sheffield–Smart, arXiv 1006.1741)

* `Lc U u x`   : the local Lipschitz constant  inf_{r>0} Lip(u, U ∩ B_r(x))
* `Tighter`, `Tight` : Definition 1.4 of the paper
* `tight_of_segments` : a sufficient condition for tightness
* `question_5_5` : for every n there is a smooth tight map from the open unit cube of ℝⁿ to ℝⁿ
  for which every set S_k, 1 ≤ k ≤ n, has interior points (S_k: the eigenspace of the largest
  eigenvalue of Duᵀ Du is k-dimensional).  This is the example asked for in Question 5.5.
-/

open Set Metric Topology
open scoped ENNReal NNReal ContDiff

namespace TightMaps

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- the local Lipschitz constant of `u` at `x`, relative to `U` -/
noncomputable def Lc (U : Set E) (u : E → F) (x : E) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ // 0 < r}, ⨆ a ∈ U ∩ ball x r, ⨆ b ∈ U ∩ ball x r, edist (u a) (u b) / edist a b

/-- `v` is tighter than `u` -/
def Tighter (U : Set E) (u v : E → F) : Prop :=
  EqOn v u (frontier U) ∧
  (⨆ x ∈ {x ∈ U | Lc U u x < Lc U v x}, Lc U v x) < ⨆ x ∈ {x ∈ U | Lc U v x < Lc U u x}, Lc U u x

/-- `u` is tight: it is Lipschitz on the closure and no Lipschitz map is tighter -/
def Tight (U : Set E) (u : E → F) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K u (closure U)) ∧
  ∀ v : E → F, (∃ K : ℝ≥0, LipschitzOnWith K v (closure U)) → ¬ Tighter U u v

omit [NormedSpace ℝ E] in
lemma exists_ball_of_Lc_lt {U : Set E} {v : E → F} {x : E} {c : ℝ≥0} (h : Lc U v x < c) :
    ∃ r > 0, ∀ a ∈ U ∩ ball x r, ∀ b ∈ U ∩ ball x r, dist (v a) (v b) ≤ c * dist a b := by
  obtain ⟨⟨r, hr⟩, h⟩ := iInf_lt_iff.1 h
  refine ⟨r, hr, fun a ha b hb => ?_⟩
  have h1 : edist (v a) (v b) / edist a b ≤ c :=
    le_trans (le_trans (le_iSup₂ (f := fun b (_ : b ∈ U ∩ ball x r) => edist (v a) (v b) / edist a b) b hb)
      (le_iSup₂ (f := fun a (_ : a ∈ U ∩ ball x r) => ⨆ b ∈ U ∩ ball x r, edist (v a) (v b) / edist a b) a ha)) h.le
  by_cases hab : a = b
  · simp [hab]
  have h0 : edist a b ≠ 0 := by simpa [edist_eq_zero] using hab
  have h2 : edist (v a) (v b) ≤ c * edist a b := (ENNReal.div_le_iff h0 (edist_ne_top a b)).1 h1
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

omit [NormedSpace ℝ E] in
lemma Lc_le_of_lipschitz {U : Set E} {v : E → F} {K : ℝ≥0} (h : LipschitzOnWith K v U) (x : E) :
    Lc U v x ≤ K := by
  refine iInf_le_of_le ⟨1, one_pos⟩ (iSup₂_le fun a ha => iSup₂_le fun b hb => ?_)
  exact ENNReal.div_le_of_le_mul (h ha.1 hb.1)

/-- from local to global on an interval -/
lemma dist_le_of_local {f : ℝ → F} {a b C : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ico a b, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), dist (f t) (f s) ≤ C * (s - t)) :
    dist (f a) (f b) ≤ C * (b - a) := by
  let S : Set ℝ := {t | dist (f a) (f t) ≤ C * (t - a)}
  have hS : IsClosed (S ∩ Icc a b) := by
    have : S ∩ Icc a b = {t ∈ Icc a b | dist (f a) (f t) ≤ C * (t - a)} := inter_comm _ _
    rw [this]
    exact IsClosed.isClosed_le (f := fun t => dist (f a) (f t)) (g := fun t => C * (t - a)) isClosed_Icc
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hf)) (by fun_prop)
  have := hS.Icc_subset_of_forall_exists_gt (by simp [S]) (fun t ht y hy => ?_)
  · exact this (right_mem_Icc.2 hab)
  obtain ⟨δ, hδ, hd⟩ := h t ht.2
  have hy' : t < y := hy
  refine ⟨min y (t + δ / 2), ?_, lt_min hy' (by linarith), min_le_left _ _⟩
  have h1 := hd (min y (t + δ / 2)) ⟨lt_min hy' (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have h2 : dist (f a) (f t) ≤ C * (t - a) := ht.1
  calc dist (f a) (f (min y (t + δ / 2))) ≤ dist (f a) (f t) + dist (f t) (f (min y (t + δ / 2))) := dist_triangle _ _ _
    _ ≤ C * (min y (t + δ / 2) - a) := by linarith

/-- the same with the condition only at interior points and up to an arbitrary error -/
lemma dist_le_of_local' {f : ℝ → F} {a b C : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ ε > 0, ∀ t ∈ Ioo a b, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), s < b → dist (f t) (f s) ≤ (C + ε) * (s - t)) :
    dist (f a) (f b) ≤ C * (b - a) := by
  have key : ∀ ε > 0, ∀ s ∈ Ioo a b, dist (f s) (f b) ≤ (C + ε) * (b - s) := by
    intro ε hε s hs
    refine dist_le_of_local hs.2.le (hf.mono (Icc_subset_Icc hs.1.le le_rfl)) (fun t ht => ?_)
    obtain ⟨δ, hδ, hd⟩ := h ε hε t ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩
    refine ⟨min δ (b - t), lt_min hδ (by linarith [ht.2]), fun s' hs' => hd s' ⟨hs'.1, ?_⟩ ?_⟩
    · linarith [hs'.2, min_le_left δ (b - t)]
    · linarith [hs'.2, min_le_right δ (b - t)]
  have key2 : ∀ s ∈ Ioo a b, dist (f s) (f b) ≤ C * (b - s) := by
    intro s hs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hbs : 0 < b - s := by linarith [hs.2]
    have := key (ε / (b - s)) (by positivity) s hs
    have h3 : (C + ε / (b - s)) * (b - s) = C * (b - s) + ε := by field_simp
    linarith
  have hcl : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le
  have hcont : ContinuousWithinAt (fun s => dist (f s) (f b)) (Ioo a b) a :=
    ((hf a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self).dist continuousWithinAt_const
  have : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto_of_tendsto hcont.tendsto (g := fun s => C * (b - s)) ?_ (eventually_nhdsWithin_of_forall key2)
  exact (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds

/-- **A sufficient condition for tightness.**  Let `u` have local Lipschitz constant at most one in `U`, and
let every point of `U` lie on an open segment in `U` whose end points `p, q` are boundary points with
`|u p - u q| ≥ |p - q|`.  Then `u` is tight. -/
theorem tight_of_segments {U : Set E} {u : E → F} (hlip : ∃ K : ℝ≥0, LipschitzOnWith K u (closure U))
    (hL : ∀ x ∈ U, Lc U u x ≤ 1)
    (hseg : ∀ x ∈ U, ∃ p ∈ frontier U, ∃ q ∈ frontier U, p ≠ q ∧ ∃ t₀ ∈ Ioo (0:ℝ) 1, x = p + t₀ • (q - p) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, p + t • (q - p) ∈ U) ∧ dist p q ≤ dist (u p) (u q)) :
    Tight U u := by
  refine ⟨hlip, fun v ⟨K, hv⟩ ⟨hbd, hlt⟩ => ?_⟩
  -- a point where `v` has a smaller constant than `u`, above the level of all increases
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
  obtain ⟨⟨hxU, hxlt⟩, hx⟩ := lt_iSup_iff.1 hx
  have hv1 : ∀ y ∈ U, Lc U v y ≤ 1 := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hmem : y ∈ {x ∈ U | Lc U u x < Lc U v x} := ⟨hy, lt_of_le_of_lt (hL y hy) hcon⟩
    have h1 := le_iSup₂ (f := fun y (_ : y ∈ {x ∈ U | Lc U u x < Lc U v x}) => Lc U v y) y hmem
    exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le hx (hL x hxU))) (not_lt.2 hcon.le)
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_of_lt_of_le hxlt (hL x hxU))
  have hc2' : (c : ℝ) < 1 := by exact_mod_cast hc2
  obtain ⟨p, hp, q, hq, hpq, t₀, ht₀, hxt, hin, hd⟩ := hseg x hxU
  set γ : ℝ → E := fun t => p + t • (q - p) with hγ
  have hγd : ∀ s t, dist (γ s) (γ t) = |s - t| * dist p q := by
    intro s t
    simp only [hγ, dist_eq_norm]
    rw [show p + s • (q - p) - (p + t • (q - p)) = (s - t) • (q - p) by module, norm_smul, Real.norm_eq_abs,
      norm_sub_rev q p]
  have hγc : Continuous γ := by fun_prop
  set ℓ := dist p q with hℓ
  have hmaps : MapsTo γ (Icc 0 1) (closure U) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · simpa [hγ, ← h] using hp.1
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · simpa [hγ, h'] using hq.1
    · exact subset_closure (hin t ⟨h, h'⟩)
  have hf : ContinuousOn (fun t => v (γ t)) (Icc 0 1) := hv.continuousOn.comp hγc.continuousOn hmaps
  have hℓ0 : 0 < ℓ := dist_pos.2 hpq
  -- `v` is 1-Lipschitz along the segment
  have hloc : ∀ ε > 0, ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), s < 1 →
      dist (v (γ t)) (v (γ s)) ≤ (ℓ + ε) * (s - t) := by
    intro ε hε t ht
    have h1 : Lc U v (γ t) < ((1 + (ε / ℓ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      refine lt_of_le_of_lt (hv1 _ (hin t ht)) ?_
      have h2 : (0 : ℝ≥0) < (ε / ℓ).toNNReal := Real.toNNReal_pos.2 (by positivity)
      have h3 : (1 : ℝ≥0) < 1 + (ε / ℓ).toNNReal := lt_add_of_pos_right 1 h2
      exact_mod_cast h3
    obtain ⟨r, hr, h⟩ := exists_ball_of_Lc_lt h1
    refine ⟨r / ℓ, by positivity, fun s hs hs1 => ?_⟩
    have hst : 0 < s - t := by linarith [hs.1]
    have hd2 : dist (γ t) (γ s) = (s - t) * ℓ := by rw [hγd, abs_sub_comm, abs_of_pos hst]
    have hsr : (s - t) * ℓ < r := by
      have : s - t < r / ℓ := by linarith [hs.2]
      exact (lt_div_iff₀ hℓ0).1 this
    have h4 := h (γ t) ⟨hin t ht, mem_ball_self hr⟩ (γ s)
      ⟨hin s ⟨by linarith [ht.1], hs1⟩, by rw [mem_ball, dist_comm, hd2]; exact hsr⟩
    rw [hd2, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)] at h4
    calc _ ≤ _ := h4
      _ = (ℓ + ε) * (s - t) := by field_simp
  -- near `x` it is shorter
  obtain ⟨r, hr, hc⟩ := exists_ball_of_Lc_lt hc1
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η < t₀ ∧ η < 1 - t₀ ∧ η < r / ℓ := by
    have h1 : 0 < min (min t₀ (1 - t₀)) (r / ℓ) :=
      lt_min (lt_min ht₀.1 (by linarith [ht₀.2])) (by positivity)
    refine ⟨min (min t₀ (1 - t₀)) (r / ℓ) / 2, by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min t₀ (1 - t₀)) (r / ℓ), min_le_left t₀ (1 - t₀)]
    · linarith [min_le_left (min t₀ (1 - t₀)) (r / ℓ), min_le_right t₀ (1 - t₀)]
    · linarith [min_le_right (min t₀ (1 - t₀)) (r / ℓ)]
  have hηr : η * ℓ < r := (lt_div_iff₀ hℓ0).1 hη3
  have hxγ : x = γ t₀ := hxt
  have hA : t₀ - η ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith [ht₀.2]⟩
  have hB : t₀ + η ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht₀.1], by linarith⟩
  have h2 : dist (v (γ (t₀ - η))) (v (γ (t₀ + η))) ≤ c * (2 * η * ℓ) := by
    have h3 := hc (γ (t₀ - η)) ⟨hin _ hA, ?_⟩ (γ (t₀ + η)) ⟨hin _ hB, ?_⟩
    · rwa [hγd, show t₀ - η - (t₀ + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)] at h3
    · rw [mem_ball, hxγ, hγd, show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη0]; exact hηr
    · rw [mem_ball, hxγ, hγd, show t₀ + η - t₀ = η by ring, abs_of_pos hη0]; exact hηr
  have h1 : dist (v (γ 0)) (v (γ (t₀ - η))) ≤ ℓ * (t₀ - η - 0) :=
    dist_le_of_local' (f := fun t => v (γ t)) hA.1 (hf.mono (Icc_subset_Icc le_rfl hA.2.le))
      (fun ε hε t ht => by
        obtain ⟨δ, hδ, h⟩ := hloc ε hε t ⟨ht.1, ht.2.trans hA.2⟩
        exact ⟨δ, hδ, fun s hs hs1 => h s hs (hs1.trans hA.2)⟩)
  have h3 : dist (v (γ (t₀ + η))) (v (γ 1)) ≤ ℓ * (1 - (t₀ + η)) :=
    dist_le_of_local' (f := fun t => v (γ t)) hB.2 (hf.mono (Icc_subset_Icc hB.1.le le_rfl))
      (fun ε hε t ht => hloc ε hε t ⟨hB.1.trans ht.1, ht.2⟩)
  have h0p : γ 0 = p := by simp [hγ]
  have h1q : γ 1 = q := by simp [hγ]
  have htot : dist (v p) (v q) < ℓ := by
    have h4 := dist_triangle4 (v (γ 0)) (v (γ (t₀ - η))) (v (γ (t₀ + η))) (v (γ 1))
    have h5 : (c : ℝ) * (2 * η * ℓ) < 2 * η * ℓ := by
      have : 0 < 2 * η * ℓ := by positivity
      nlinarith
    rw [h0p, h1q] at h4
    rw [h0p] at h1
    rw [h1q] at h3
    nlinarith
  rw [hbd hp, hbd hq] at htot
  exact absurd hd (not_le.2 htot)

end General
/-! ## The example -/
section Example

/-- a smooth function with values in `[1/2, 1]`, equal to `1` on `(-∞, 1/2]` and smaller than `1` on `(1/2, ∞)` -/
noncomputable def ψ (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1 / 2) / 2

/-- the smooth function with `φ 0 = 0` and `φ' = ψ` -/
noncomputable def φ (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, ψ s

lemma ψ_contDiff : ContDiff ℝ ∞ ψ := by
  unfold ψ
  exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).div_const 2)

lemma ψ_pos (t : ℝ) : 0 < ψ t := by
  have := Real.smoothTransition.le_one (t - 1 / 2); unfold ψ; linarith

lemma ψ_le (t : ℝ) : ψ t ≤ 1 := by
  have := Real.smoothTransition.nonneg (t - 1 / 2); unfold ψ; linarith

lemma ψ_eq {t : ℝ} (h : t ≤ 1 / 2) : ψ t = 1 := by
  unfold ψ; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma ψ_lt {t : ℝ} (h : 1 / 2 < t) : ψ t < 1 := by
  have := Real.smoothTransition.pos_of_pos (show 0 < t - 1 / 2 by linarith); unfold ψ; linarith

lemma φ_hasDerivAt (t : ℝ) : HasDerivAt φ (ψ t) t :=
  intervalIntegral.integral_hasDerivAt_right (ψ_contDiff.continuous.intervalIntegrable _ _)
    (ψ_contDiff.continuous.stronglyMeasurableAtFilter _ _) ψ_contDiff.continuous.continuousAt

lemma φ_deriv : deriv φ = ψ := funext fun t => (φ_hasDerivAt t).deriv

lemma φ_contDiff : ContDiff ℝ ∞ φ :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (φ_hasDerivAt t).differentiableAt, by rw [φ_deriv]; exact ψ_contDiff⟩

lemma φ_lipschitz : LipschitzWith 1 φ := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t => (φ_hasDerivAt t).differentiableAt) (fun t => ?_)
  rw [φ_deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (ψ_pos t)]
  exact ψ_le t

variable {n : ℕ}

/-- the coordinate functions: the first one is the identity, the others are `φ` -/
noncomputable def co (i : Fin (n + 1)) : ℝ → ℝ := if i = 0 then id else φ
/-- their derivatives -/
noncomputable def dco (i : Fin (n + 1)) : ℝ → ℝ := if i = 0 then fun _ => 1 else ψ

lemma co_hasDerivAt (i : Fin (n + 1)) (t : ℝ) : HasDerivAt (co i) (dco i t) t := by
  unfold co dco; split_ifs
  · exact hasDerivAt_id t
  · exact φ_hasDerivAt t

lemma co_contDiff (i : Fin (n + 1)) : ContDiff ℝ ∞ (co i) := by
  unfold co; split_ifs
  · exact contDiff_id
  · exact φ_contDiff

lemma co_lipschitz (i : Fin (n + 1)) (s t : ℝ) : |co i s - co i t| ≤ |s - t| := by
  unfold co; split_ifs
  · exact le_rfl
  · simpa [Real.dist_eq] using φ_lipschitz.dist_le_mul s t

lemma dco_pos (i : Fin (n + 1)) (t : ℝ) : 0 < dco i t := by
  unfold dco; split_ifs; exacts [one_pos, ψ_pos t]

lemma dco_le (i : Fin (n + 1)) (t : ℝ) : dco i t ≤ 1 := by
  unfold dco; split_ifs; exacts [le_rfl, ψ_le t]

/-- the map `u(x) = (x₀, φ(x₁), …, φ(x_n))` -/
noncomputable def u (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => co i (x i)

/-- the open unit cube -/
def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}

lemma cube_isOpen : IsOpen (cube n) := by
  have : cube n = ⋂ i, (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x i) ⁻¹' Ioo (0:ℝ) 1 := by
    ext x; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

lemma u_contDiff : ContDiff ℝ ∞ (u (n := n)) := by
  rw [contDiff_euclidean]
  intro i
  exact (co_contDiff i).comp (contDiff_euclidean.1 contDiff_id i)

lemma u_lipschitz : LipschitzWith 1 (u (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact pow_le_pow_left₀ (abs_nonneg _) (co_lipschitz i _ _) 2

theorem u_tight : Tight (cube n) (u (n := n)) := by
  classical
  refine tight_of_segments ⟨1, u_lipschitz.lipschitzOnWith⟩
    (fun x _ => by simpa using Lc_le_of_lipschitz (u_lipschitz.lipschitzOnWith (s := cube n)) x) (fun x hx => ?_)
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let p := x - (x 0) • e
  let q := x + (1 - x 0) • e
  have hpq : q - p = e := by simp only [p, q]; module
  have hcoord : ∀ t : ℝ, ∀ i, (p + t • (q - p)) i = if i = 0 then t else x i := by
    intro t i
    rw [hpq]
    by_cases hi : i = 0 <;> simp [p, e, hi]
  have hin : ∀ t ∈ Ioo (0:ℝ) 1, p + t • (q - p) ∈ cube n := by
    intro t ht i
    rw [hcoord]; split_ifs
    exacts [ht, hx i]
  have hγ : Continuous fun t : ℝ => p + t • (q - p) := by fun_prop
  have hcl : ∀ t ∈ Icc (0:ℝ) 1, p + t • (q - p) ∈ closure (cube n) := by
    intro t ht
    have h1 : t ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    exact map_mem_closure (f := fun t : ℝ => p + t • (q - p)) hγ h1 hin
  have h0 : p = p + (0:ℝ) • (q - p) := by simp
  have h1 : q = p + (1:ℝ) • (q - p) := by simp
  have hfr : ∀ y, y ∈ closure (cube n) → y ∉ cube n → y ∈ frontier (cube n) := by
    intro y hy hy'
    rw [frontier, cube_isOpen.interior_eq]; exact ⟨hy, hy'⟩
  have hp0 : p 0 = 0 := by have := hcoord 0 0; rw [← h0] at this; simpa using this
  have hq0 : q 0 = 1 := by have := hcoord 1 0; rw [← h1] at this; simpa using this
  refine ⟨p, hfr p (by rw [h0]; exact hcl 0 (by simp)) (fun h => ?_), q,
    hfr q (by rw [h1]; exact hcl 1 (by simp)) (fun h => ?_), ?_, x 0, hx 0, ?_, hin, ?_⟩
  · have := (h 0).1; rw [hp0] at this; exact lt_irrefl _ this
  · have := (h 0).2; rw [hq0] at this; exact lt_irrefl _ this
  · intro h; rw [h, hq0] at hp0; exact one_ne_zero hp0
  · rw [hpq]; simp only [p]; module
  · have h2 : dist p q = 1 := by rw [dist_comm, dist_eq_norm, hpq]; simp [e]
    have h3 : u q - u p = e := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [u, co, hp0, hq0, e]
      · have h4 := hcoord 0 i; rw [← h0] at h4
        have h5 := hcoord 1 i; rw [← h1] at h5
        simp [u, h4, h5, hi, e]
    rw [h2, dist_comm, dist_eq_norm, h3]; simp [e]

/-- the multiplicity of the number `μ` as an eigenvalue of `Du(x)ᵀ Du(x)` -/
noncomputable def mult {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (u : E → F) (x : E) (μ : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace
    ((ContinuousLinearMap.adjoint (fderiv ℝ u x) ∘L fderiv ℝ u x : E →L[ℝ] E) : E →ₗ[ℝ] E) μ)

/-- `S u k`: the points at which the eigenspace of the largest eigenvalue of `Duᵀ Du` is `k`-dimensional -/
def S {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (u : E → F) (k : ℕ) : Set E :=
  {x | ∃ μ : ℝ, mult u x μ = k ∧ 0 < mult u x μ ∧ ∀ ν : ℝ, 0 < mult u x ν → ν ≤ μ}

lemma u_fderiv (x h : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (fderiv ℝ u x h) i = dco i (x i) * h i := by
  have hd : DifferentiableAt ℝ (u (n := n)) x := u_contDiff.differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => (u (n := n) y) i) ((EuclideanSpace.proj i : _ →L[ℝ] ℝ) ∘L fderiv ℝ u x) x :=
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => co i (y i))
      (dco i (x i) • (EuclideanSpace.proj i : _ →L[ℝ] ℝ)) x :=
    (co_hasDerivAt i (x i)).comp_hasFDerivAt x (EuclideanSpace.proj i : _ →L[ℝ] ℝ).hasFDerivAt
  have h3 := congrArg (fun L => L h) (h1.unique h2)
  simpa using h3

lemma mem_eigenspace (x h : EuclideanSpace ℝ (Fin (n + 1))) (μ : ℝ) :
    h ∈ Module.End.eigenspace ((ContinuousLinearMap.adjoint (fderiv ℝ u x) ∘L fderiv ℝ u x :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) μ ↔
      ∀ i, (dco i (x i)) ^ 2 * h i = μ * h i := by
  rw [Module.End.mem_eigenspace_iff]
  have key : ∀ i, (ContinuousLinearMap.adjoint (fderiv ℝ u x) (fderiv ℝ u x h)) i = (dco i (x i)) ^ 2 * h i := by
    intro i
    have h1 : inner ℝ (EuclideanSpace.single i (1:ℝ)) (ContinuousLinearMap.adjoint (fderiv ℝ u x) (fderiv ℝ u x h))
        = inner ℝ (fderiv ℝ u x (EuclideanSpace.single i (1:ℝ))) (fderiv ℝ u x h) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    rw [EuclideanSpace.inner_single_left] at h1
    simp only [map_one, one_mul] at h1
    rw [h1, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [u_fderiv]; ring
    · intro j _ hj; simp [u_fderiv, hj]
    · simp
  constructor
  · intro h1 i
    rw [← key i]
    have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i) h1
    simpa using this
  · intro h1
    ext i
    have := (key i).trans (h1 i)
    simpa using this

lemma mult_one (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mult u x 1 = (Finset.univ.filter fun i => dco i (x i) = 1).card := by
  classical
  set s := Finset.univ.filter fun i => dco i (x i) = 1 with hs
  have hmem : ∀ i, i ∈ s ↔ (dco i (x i)) ^ 2 = 1 := by
    intro i
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [dco_pos i (x i)]
  unfold mult
  let f : Module.End.eigenspace ((ContinuousLinearMap.adjoint (fderiv ℝ u x) ∘L fderiv ℝ u x :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) (1:ℝ) ≃ₗ[ℝ] (s → ℝ) :=
    { toFun := fun h i => (h : EuclideanSpace ℝ (Fin (n + 1))) i
      map_add' := fun a b => by ext i; rfl
      map_smul' := fun a b => by ext i; rfl
      invFun := fun g => ⟨WithLp.toLp 2 fun i => if hi : i ∈ s then g ⟨i, hi⟩ else 0, by
        rw [mem_eigenspace]; intro i
        by_cases hi : i ∈ s
        · simp [hi, (hmem i).1 hi]
        · simp [hi]⟩
      left_inv := fun h => by
        ext i
        have h1 := (mem_eigenspace x h 1).1 h.2 i
        by_cases hi : i ∈ s
        · simp [hi]
        · have h2 : (dco i (x i)) ^ 2 ≠ 1 := fun h => hi ((hmem i).2 h)
          have h3 : ((dco i (x i)) ^ 2 - 1) * (h : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by linarith
          have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)
          simp [hi, h4]
      right_inv := fun g => by ext i; simp }
  rw [f.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

lemma eigenvalue_le (x : EuclideanSpace ℝ (Fin (n + 1))) (ν : ℝ) (h : 0 < mult u x ν) : ν ≤ 1 := by
  unfold mult at h
  have := Module.finrank_pos_iff.1 h
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : Module.End.eigenspace
    ((ContinuousLinearMap.adjoint (fderiv ℝ u x) ∘L fderiv ℝ u x :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) ν)
  have hv1 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv1 (by ext i; simpa using hcon i)
  have h1 := (mem_eigenspace x v ν).1 hv i
  have h2 : (dco i (x i)) ^ 2 = ν := mul_right_cancel₀ hi h1
  rw [← h2]
  exact pow_le_one₀ (dco_pos i _).le (dco_le i _)

/-- **Question 5.5** (the example).  In every dimension `n + 1` there is a smooth tight map of the open unit cube
into `ℝ^(n+1)` such that each of the sets `S₁, …, S_{n+1}` has a non-empty interior in the cube. -/
theorem question_5_5 (n : ℕ) :
    ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ ∞ u ∧ Tight (cube n) u ∧
      ∀ k, 1 ≤ k → k ≤ n + 1 → (interior (S u k ∩ cube n)).Nonempty := by
  classical
  refine ⟨u, u_contDiff, u_tight, fun k hk1 hk2 => ?_⟩
  -- the first `k` coordinates in `(0, 1/2)`, the others in `(1/2, 1)`
  let I : Fin (n + 1) → Set ℝ := fun i => if (i : ℕ) < k then Ioo 0 (1 / 2) else Ioo (1 / 2) 1
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ∀ i, x i ∈ I i}
  have hI : ∀ i, I i ⊆ Ioo 0 1 := by
    intro i t ht; simp only [I] at ht; split_ifs at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV : IsOpen V := by
    have : V = ⋂ i, (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x i) ⁻¹' I i := by ext x; simp [V]
    rw [this]
    refine isOpen_iInter_of_finite fun i => IsOpen.preimage (by fun_prop) ?_
    simp only [I]; split_ifs <;> exact isOpen_Ioo
  have hsub : V ⊆ S u k ∩ cube n := by
    intro x hx
    refine ⟨?_, fun i => hI i (hx i)⟩
    have hcard : mult u x 1 = k := by
      rw [mult_one]
      have : (Finset.univ.filter fun i : Fin (n + 1) => dco i (x i) = 1) =
          Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k := by
        refine Finset.filter_congr fun i _ => ?_
        have hxi := hx i
        simp only [I] at hxi
        by_cases hi : (i : ℕ) < k
        · rw [ite_eq_left hi] at hxi
          simp only [hi, iff_true]
          unfold dco; split_ifs
          exacts [rfl, ψ_eq hxi.2.le]
        · rw [ite_eq_right hi] at hxi
          have hi0 : i ≠ 0 := by rintro rfl; exact hi (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
          simp only [hi, iff_false]
          unfold dco; rw [ite_eq_right hi0]
          exact (ψ_lt hxi.1).ne
      rw [this, Fin.card_filter_val_lt]; exact min_eq_right hk2
    exact ⟨1, hcard, by rw [hcard]; exact hk1, eigenvalue_le x⟩
  refine ⟨WithLp.toLp 2 fun i => if (i : ℕ) < k then 1 / 4 else 3 / 4, interior_maximal hsub hV ?_⟩
  intro i
  simp only [I]; split_ifs <;> norm_num

end Example
end TightMaps

#print axioms TightMaps.tight_of_segments
#print axioms TightMaps.question_5_5
