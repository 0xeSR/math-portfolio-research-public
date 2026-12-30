import Mathlib

/-!
# One coupling law that synchronizes every network of rotations

Main statements (every finite connected graph, all positive weights):

* `lines_consensus`: lines through the origin in `ℝ^m`, any `m`.  If the potential `φ` of the angle satisfies
  `Good φ` (for instance `φ' ≥ 0` and `φ'' < 0` on `(0, π/2]`, see `good_of_deriv`), then every local minimum
  of the energy is consensus.
* `rotations_consensus`: the same for rotation matrices in `SO(3)` and potentials of the relative rotation angle.
* `quadratic_law`, `power_law`: the potentials `θ (2π - θ)` and `θ ^ p`, `0 < p < 1`.
* `rotation_averaging`: rotation averaging with exact data and loss `θ ^ p` has no spurious local minimum.

Idea: move all lines by `x ↦ x + t (E_ab + E_ba) x`.  Averaged over `a, b`, the second derivative of the angle
between two lines is zero (`moments`), so a concave function of the angle decreases on average.
-/

open Finset Filter Topology Real InnerProductGeometry

namespace RotationSync

/-! ### Calculus -/

/-- second symmetric difference quotient -/
lemma second_diff {f f' : ℝ → ℝ} {L : ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (f' t) t)
    (h' : HasDerivAt f' L 0) :
    Tendsto (fun t => (f t + f (-t) - 2 * f 0) / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hc : ContinuousAt f 0 := h.self_of_nhds.continuousAt
  have hs : Tendsto (fun t => t⁻¹ * (f' t - f' 0)) (𝓝[≠] 0) (𝓝 L) := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 h'; simpa using this
  have hneg' : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hneg.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => f' t - f' (-t)) (g' := fun t => 2 * t)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [h, hneg.eventually h] with t h1 h2
    have h3 : HasDerivAt (fun t => f (-t)) (-(f' (-t))) t := by
      have := h2.comp t (hasDerivAt_neg t); rw [mul_neg_one] at this; exact this
    have := (h1.add h3).sub_const (2 * f 0)
    simpa [sub_eq_add_neg] using this
  · refine Eventually.of_forall fun t => ?_
    simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · have h1 : Tendsto (fun t => f t + f (-t) - 2 * f 0) (𝓝 0) (𝓝 (f 0 + f 0 - 2 * f 0)) :=
      ((hc.tendsto).add (hc.tendsto.comp hneg)).sub_const _
    rw [show f 0 + f 0 - 2 * f 0 = 0 by ring] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h2 := ((hs.add (hs.comp hneg')).const_mul (1/2 : ℝ))
    rw [show (1/2:ℝ) * (L + L) = L by ring] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [Function.comp_apply]; field_simp; ring

/-- the angle between `x + t S x` and `y + t S y`: first derivative and second difference at `0` -/
lemma arccos_calc {c n1 n2 p1 p2 q1 q2 : ℝ} (hc : c ^ 2 < 1) (g : ℝ → ℝ)
    (hg : ∀ t, g t = arccos ((c + n1 * t + n2 * t ^ 2) /
      (√(1 + p1 * t + p2 * t ^ 2) * √(1 + q1 * t + q2 * t ^ 2)))) :
    HasDerivAt g ((c * (p1 + q1) / 2 - n1) / √(1 - c ^ 2)) 0 ∧
    Tendsto (fun t => (g t + g (-t) - 2 * g 0) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (((n1 * (p1 + q1) + c * (2 * p2 - p1 ^ 2 + 2 * q2 - q1 ^ 2)) / 2 - 2 * n2) / √(1 - c ^ 2)
        - (c * (p1 + q1) / 2 - n1) * (p1 + q1 - 2 * c * n1) /
          (2 * (1 - c ^ 2) * √(1 - c ^ 2)))) := by
  set N : ℝ → ℝ := fun t => c + n1 * t + n2 * t ^ 2 with hN
  set P : ℝ → ℝ := fun t => 1 + p1 * t + p2 * t ^ 2 with hP
  set Q : ℝ → ℝ := fun t => 1 + q1 * t + q2 * t ^ 2 with hQ
  have poly : ∀ a b d t : ℝ, HasDerivAt (fun t => a + b * t + d * t ^ 2) (b + 2 * d * t) t := by
    intro a b d t
    have h1 : HasDerivAt (fun t : ℝ => a + b * t) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add a
    have h2 : HasDerivAt (fun t : ℝ => d * t ^ 2) (d * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul d
    have := h1.add h2
    convert this using 1; ring
  have polyc : ∀ a b d : ℝ, Continuous (fun t : ℝ => a + b * t + d * t ^ 2) := by
    intro a b d; fun_prop
  have dN := poly c n1 n2
  have dP := poly 1 p1 p2
  have dQ := poly 1 q1 q2
  set M : ℝ → ℝ := fun t =>
    N t * ((p1 + 2 * p2 * t) / P t + (q1 + 2 * q2 * t) / Q t) / 2 - (n1 + 2 * n2 * t) with hM
  set Δ : ℝ → ℝ := fun t => P t * Q t - N t ^ 2 with hΔ
  have hP0 : P 0 = 1 := by simp [hP]
  have hQ0 : Q 0 = 1 := by simp [hQ]
  have hN0 : N 0 = c := by simp [hN]
  have hD0 : Δ 0 = 1 - c ^ 2 := by simp [hΔ, hP0, hQ0, hN0]
  have hD0' : 0 < 1 - c ^ 2 := by linarith
  have hM0 : M 0 = c * (p1 + q1) / 2 - n1 := by simp [hM, hP0, hQ0, hN0]
  have hΔc : Continuous Δ := ((polyc 1 p1 p2).mul (polyc 1 q1 q2)).sub ((polyc c n1 n2).pow 2)
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < P t ∧ 0 < Q t ∧ 0 < Δ t := by
    have e1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < P t :=
      (polyc 1 p1 p2).continuousAt.eventually (lt_mem_nhds (by change 0 < P 0; rw [hP0]; norm_num))
    have e2 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < Q t :=
      (polyc 1 q1 q2).continuousAt.eventually (lt_mem_nhds (by change 0 < Q 0; rw [hQ0]; norm_num))
    have e3 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < Δ t :=
      hΔc.continuousAt.eventually (lt_mem_nhds (by rw [hD0]; exact hD0'))
    filter_upwards [e1, e2, e3] with t a b c using ⟨a, b, c⟩
  have hder : ∀ t, 0 < P t → 0 < Q t → 0 < Δ t → HasDerivAt g (M t / √(Δ t)) t := by
    intro t hPt hQt hDt
    have hr : 0 < √(P t) := sqrt_pos.2 hPt
    have hs : 0 < √(Q t) := sqrt_pos.2 hQt
    have hd : 0 < √(Δ t) := sqrt_pos.2 hDt
    have r2 : √(P t) ^ 2 = P t := sq_sqrt hPt.le
    have s2 : √(Q t) ^ 2 = Q t := sq_sqrt hQt.le
    have d2 : √(Δ t) ^ 2 = Δ t := sq_sqrt hDt.le
    have dr : HasDerivAt (fun t => √(P t)) ((p1 + 2 * p2 * t) / (2 * √(P t))) t :=
      (dP t).sqrt hPt.ne'
    have ds : HasDerivAt (fun t => √(Q t)) ((q1 + 2 * q2 * t) / (2 * √(Q t))) t :=
      (dQ t).sqrt hQt.ne'
    have h1 := (dN t).div (dr.mul ds) (by simp only [Pi.mul_apply]; positivity)
    have hgeq : g = arccos ∘ (fun t => N t / (√(P t) * √(Q t))) := funext fun t => by rw [hg]; rfl
    have key : 1 - (N t / (√(P t) * √(Q t))) ^ 2 = (√(Δ t) / (√(P t) * √(Q t))) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, r2, s2, d2]
      have : P t * Q t ≠ 0 := by positivity
      rw [show Δ t = P t * Q t - N t ^ 2 from rfl, sub_div, div_self this]
    have hlt : (N t / (√(P t) * √(Q t))) ^ 2 < 1 := by
      have : 0 < (√(Δ t) / (√(P t) * √(Q t))) ^ 2 := by positivity
      linarith
    have h2 := (hasDerivAt_arccos (x := N t / (√(P t) * √(Q t)))
      (by intro h; rw [h] at hlt; norm_num at hlt)
      (by intro h; rw [h] at hlt; norm_num at hlt)).comp t h1
    rw [hgeq]
    convert h2 using 1
    rw [key, sqrt_sq (by positivity)]
    have hMt : M t = N t * ((p1 + 2 * p2 * t) / √(P t) ^ 2 + (q1 + 2 * q2 * t) / √(Q t) ^ 2) / 2
        - (n1 + 2 * n2 * t) := by rw [r2, s2]
    rw [hMt]
    simp only [Pi.mul_apply]
    generalize √(P t) = r at *; generalize √(Q t) = s at *; generalize √(Δ t) = d at *
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have := hder 0 (by rw [hP0]; norm_num) (by rw [hQ0]; norm_num) (by rw [hD0]; exact hD0')
    rwa [hM0, hD0] at this
  · refine second_diff (f' := fun t => M t / √(Δ t))
      (h0.mono fun t ht => hder t ht.1 ht.2.1 ht.2.2) ?_
    have lin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + 2 * b * t) (2 * b) 0 := by
      intro a b; simpa using ((hasDerivAt_id (0:ℝ)).const_mul (2 * b)).const_add a
    have dM : HasDerivAt M
        ((n1 * (p1 + q1) + c * (2 * p2 - p1 ^ 2 + 2 * q2 - q1 ^ 2)) / 2 - 2 * n2) 0 := by
      have a1 := (lin p1 p2).div (dP 0) (by change P 0 ≠ 0; rw [hP0]; norm_num)
      have a2 := (lin q1 q2).div (dQ 0) (by change Q 0 ≠ 0; rw [hQ0]; norm_num)
      have a3 : HasDerivAt M _ 0 := (((dN 0).mul (a1.add a2)).div_const 2).sub (lin n1 n2)
      refine a3.congr_deriv ?_
      simp only [Pi.add_apply, Pi.div_apply]; norm_num
      left; ring
    have dΔ : HasDerivAt Δ (p1 + q1 - 2 * c * n1) 0 := by
      have a3 := ((dP 0).mul (dQ 0)).sub ((dN 0).pow 2)
      convert a3 using 1
      simp
    have dS := dΔ.sqrt (by rw [hD0]; exact hD0'.ne')
    have := dM.div dS (by rw [hD0]; exact (sqrt_pos.2 hD0').ne')
    convert this using 1
    rw [hM0, hD0]
    have hd : 0 < √(1 - c ^ 2) := sqrt_pos.2 hD0'
    have d2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt hD0'.le
    have d3 : 2 * (1 - c ^ 2) * √(1 - c ^ 2) = 2 * √(1 - c ^ 2) ^ 3 := by
      rw [show √(1 - c ^ 2) ^ 3 = √(1 - c ^ 2) ^ 2 * √(1 - c ^ 2) by ring, d2]; ring
    rw [d3]
    generalize √(1 - c ^ 2) = d at *
    field_simp

/-! ### Averages over the symmetric matrices `E_ab + E_ba` -/

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- the symmetric linear map `E_ab + E_ba` -/
noncomputable def S {m : ℕ} (a b : Fin m) (x : E m) : E m :=
  x a • EuclideanSpace.single b (1:ℝ) + x b • EuclideanSpace.single a (1:ℝ)

lemma S_smul {m : ℕ} (a b : Fin m) (r : ℝ) (x : E m) : S a b (r • x) = r • S a b x := by
  simp [S, smul_smul, smul_add]

lemma inner_S {m : ℕ} (a b : Fin m) (x y : E m) : ⟪x, S a b y⟫ = x a * y b + x b * y a := by
  simp [S, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; ring

lemma inner_S_S {m : ℕ} (a b : Fin m) (x y : E m) :
    ⟪S a b x, S a b y⟫ = x a * y a + x b * y b + (if a = b then x a * y b + x b * y a else 0) := by
  rw [inner_S]
  by_cases h : a = b
  · subst h; simp [S]; ring
  · have h' : b ≠ a := fun e => h e.symm
    simp [S, h, h']; ring

lemma sum2 {m : ℕ} (k : ℝ) (f g : Fin m → ℝ) :
    ∑ a, ∑ b, k * (f a * g b) = k * ((∑ a, f a) * ∑ b, g b) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

lemma sum2_ite {m : ℕ} (k : ℝ) (f : Fin m → Fin m → ℝ) :
    ∑ a, ∑ b, k * (if a = b then f a b else 0) = k * ∑ a, f a a := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]; simp

/-- For unit vectors the angle is a martingale for the random symmetric direction: the averaged second
derivative vanishes, while the averaged squared first derivative is positive. -/
lemma moments {m : ℕ} (x y : Fin m → ℝ) (c : ℝ) (hA : ∑ a, x a * x a = 1) (hB : ∑ a, y a * y a = 1)
    (hC : ∑ a, x a * y a = c) (p q n p2 q2 n2 : Fin m → Fin m → ℝ)
    (hp : ∀ a b, p a b = 2 * (x a * x b)) (hq : ∀ a b, q a b = 2 * (y a * y b))
    (hn : ∀ a b, n a b = x a * y b + x b * y a)
    (hp2 : ∀ a b, p2 a b = x a * x a + x b * x b + (if a = b then x a * x b + x b * x a else 0))
    (hq2 : ∀ a b, q2 a b = y a * y a + y b * y b + (if a = b then y a * y b + y b * y a else 0))
    (hn2 : ∀ a b, n2 a b = x a * y a + x b * y b + (if a = b then x a * y b + x b * y a else 0)) :
    (∑ a, ∑ b, ((2 * n a b * (2 * p a b + 2 * q a b) +
        c * (2 * p2 a b - (2 * p a b) ^ 2 + 2 * q2 a b - (2 * q a b) ^ 2)) / 2 - 2 * n2 a b) = 0) ∧
    (∑ a, ∑ b, (c * (2 * p a b + 2 * q a b) / 2 - 2 * n a b) *
        (2 * p a b + 2 * q a b - 2 * c * (2 * n a b)) = 0) ∧
    (∑ a, ∑ b, (c * (2 * p a b + 2 * q a b) / 2 - 2 * n a b) ^ 2 = 8 * (1 - c ^ 2) ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X : Fin m → ℝ, ∀ a, X a = x a * x a := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin m → ℝ, ∀ a, Y a = y a * y a := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin m → ℝ, ∀ a, Z a = x a * y a := ⟨_, fun _ => rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Fin m → ℝ, ∀ a, O a = 1 := ⟨_, fun _ => rfl⟩
  have sX : ∑ a, X a = 1 := by simp only [hX]; exact hA
  have sY : ∑ a, Y a = 1 := by simp only [hY]; exact hB
  have sZ : ∑ a, Z a = c := by simp only [hZ]; exact hC
  have sO : ∑ a, O a = m := by simp [hO]
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ a b, (2 * n a b * (2 * p a b + 2 * q a b) +
        c * (2 * p2 a b - (2 * p a b) ^ 2 + 2 * q2 a b - (2 * q a b) ^ 2)) / 2 - 2 * n2 a b =
        4 * (X a * Z b) + 4 * (Z a * X b) + 4 * (Z a * Y b) + 4 * (Y a * Z b)
        + c * (X a * O b) + c * (O a * X b) + c * (Y a * O b) + c * (O a * Y b)
        + (-8 * c) * (X a * X b) + (-8 * c) * (Y a * Y b) + (-2) * (Z a * O b) + (-2) * (O a * Z b)
        + c * (if a = b then x a * x b + x b * x a else 0)
        + c * (if a = b then y a * y b + y b * y a else 0)
        + (-2) * (if a = b then x a * y b + x b * y a else 0) := by
      intro a b; rw [hp, hq, hn, hp2, hq2, hn2]; simp only [hX, hY, hZ, hO]; ring
    simp only [e, Finset.sum_add_distrib, sum2, sum2_ite, sX, sY, sZ, sO, hA, hB, hC]
    ring
  · have e : ∀ a b, (c * (2 * p a b + 2 * q a b) / 2 - 2 * n a b) *
        (2 * p a b + 2 * q a b - 2 * c * (2 * n a b)) =
        (8 * c) * (X a * X b) + (8 * c) * (Y a * Y b) + (16 * c) * (Z a * Z b)
        + (-8 * c ^ 2 - 8) * (X a * Z b) + (-8 * c ^ 2 - 8) * (Z a * X b)
        + (-8 * c ^ 2 - 8) * (Z a * Y b) + (-8 * c ^ 2 - 8) * (Y a * Z b)
        + (8 * c) * (X a * Y b) + (8 * c) * (Y a * X b) + (16 * c) * (Z a * Z b) := by
      intro a b; rw [hp, hq, hn]; simp only [hX, hY, hZ]; ring
    simp only [e, Finset.sum_add_distrib, sum2, sX, sY, sZ]; ring
  · have e : ∀ a b, (c * (2 * p a b + 2 * q a b) / 2 - 2 * n a b) ^ 2 =
        (4 * c ^ 2) * (X a * X b) + (4 * c ^ 2) * (Y a * Y b) + (8 * c ^ 2) * (Z a * Z b)
        + (-8 * c) * (X a * Z b) + (-8 * c) * (Z a * X b)
        + (-8 * c) * (Z a * Y b) + (-8 * c) * (Y a * Z b)
        + 4 * (X a * Y b) + 4 * (Y a * X b) + 8 * (Z a * Z b) := by
      intro a b; rw [hp, hq, hn]; simp only [hX, hY, hZ]; ring
    simp only [e, Finset.sum_add_distrib, sum2, sX, sY, sZ]; ring

lemma angle_formula {m : ℕ} (a b : Fin m) (x y : E m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    angle (x + t • S a b x) (y + t • S a b y) =
      arccos ((⟪x, y⟫ + (2 * (x a * y b + x b * y a)) * t + ⟪S a b x, S a b y⟫ * t ^ 2) /
      (√(1 + (2 * (2 * (x a * x b))) * t + ⟪S a b x, S a b x⟫ * t ^ 2) *
       √(1 + (2 * (2 * (y a * y b))) * t + ⟪S a b y, S a b y⟫ * t ^ 2))) := by
  have h1 : ∀ u v : E m, ⟪u + t • S a b u, v + t • S a b v⟫ =
      ⟪u, v⟫ + (2 * (u a * v b + u b * v a)) * t + ⟪S a b u, S a b v⟫ * t ^ 2 := by
    intro u v
    have e1 : ⟪S a b u, v⟫ = u a * v b + u b * v a := by rw [real_inner_comm, inner_S]; ring
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_S, e1]
    simp only [conj_trivial]; ring
  have h2 : ∀ u : E m, ‖u‖ = 1 → ‖u + t • S a b u‖ =
      √(1 + (2 * (2 * (u a * u b))) * t + ⟪S a b u, S a b u⟫ * t ^ 2) := by
    intro u hu
    rw [norm_eq_sqrt_real_inner, h1, real_inner_self_eq_norm_sq, hu]; congr 1; ring
  rw [angle, h1, h2 x hx, h2 y hy]

lemma edge_avg_unit {m : ℕ} (x y : E m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫ ^ 2 < 1) :
    ∃ g1 g2 : Fin m → Fin m → ℝ,
      (∀ a b, HasDerivAt (fun t : ℝ => angle (x + t • S a b x) (y + t • S a b y)) (g1 a b) 0) ∧
      (∀ a b, Tendsto (fun t : ℝ => (angle (x + t • S a b x) (y + t • S a b y)
        + angle (x + (-t) • S a b x) (y + (-t) • S a b y) - 2 * angle x y) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (g2 a b))) ∧
      ∑ a, ∑ b, g2 a b = 0 ∧ 0 < ∑ a, ∑ b, g1 a b ^ 2 := by
  set c := ⟪x, y⟫ with hc
  have hsum : ∀ u v : E m, ⟪u, v⟫ = ∑ a, u a * v a := by
    intro u v; simp [PiLp.inner_apply, mul_comm]
  have hA : ∑ a, x a * x a = 1 := by rw [← hsum, real_inner_self_eq_norm_sq, hx]; norm_num
  have hB : ∑ a, y a * y a = 1 := by rw [← hsum, real_inner_self_eq_norm_sq, hy]; norm_num
  have hC : ∑ a, x a * y a = c := by rw [← hsum]
  obtain ⟨m1, m2, m3⟩ := moments (fun a => x a) (fun a => y a) c hA hB hC
    (fun a b => 2 * (x a * x b)) (fun a b => 2 * (y a * y b)) (fun a b => x a * y b + x b * y a)
    (fun a b => ⟪S a b x, S a b x⟫) (fun a b => ⟪S a b y, S a b y⟫) (fun a b => ⟪S a b x, S a b y⟫)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a b => inner_S_S a b x x) (fun a b => inner_S_S a b y y) (fun a b => inner_S_S a b x y)
  have hD : 0 < 1 - c ^ 2 := by linarith
  have hd : 0 < √(1 - c ^ 2) := sqrt_pos.2 hD
  have key := fun a b => arccos_calc hxy
    (fun t : ℝ => angle (x + t • S a b x) (y + t • S a b y)) (angle_formula a b x y hx hy)
  refine ⟨_, fun a b => ((2 * (x a * y b + x b * y a) * (2 * (2 * (x a * x b)) + 2 * (2 * (y a * y b))) +
      c * (2 * ⟪S a b x, S a b x⟫ - (2 * (2 * (x a * x b))) ^ 2 + 2 * ⟪S a b y, S a b y⟫ -
        (2 * (2 * (y a * y b))) ^ 2)) / 2 - 2 * ⟪S a b x, S a b y⟫) / √(1 - c ^ 2) -
      (c * (2 * (2 * (x a * x b)) + 2 * (2 * (y a * y b))) / 2 - 2 * (x a * y b + x b * y a)) *
        (2 * (2 * (x a * x b)) + 2 * (2 * (y a * y b)) - 2 * c * (2 * (x a * y b + x b * y a))) /
        (2 * (1 - c ^ 2) * √(1 - c ^ 2)), fun a b => (key a b).1, fun a b => ?_, ?_, ?_⟩
  · have := (key a b).2
    simpa only [zero_smul, add_zero] using this
  · have e : ∀ U W : Fin m → Fin m → ℝ, ∑ a, ∑ b, U a b = 0 → ∑ a, ∑ b, W a b = 0 → ∀ k l : ℝ,
        ∑ a, ∑ b, (U a b / k - W a b / l) = 0 := by
      intro U W hU hW k l
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hU, hW]; simp
    exact e _ _ m1 m2 _ _
  · have : ∑ a, ∑ b, ((c * (2 * (2 * (x a * x b)) + 2 * (2 * (y a * y b))) / 2 -
        2 * (x a * y b + x b * y a)) / √(1 - c ^ 2)) ^ 2 = 8 * (1 - c ^ 2) := by
      simp only [div_pow, ← Finset.sum_div]
      rw [m3, sq_sqrt hD.le]; field_simp
    rw [this]; positivity

lemma edge_avg {m : ℕ} (x y : E m) (hx : x ≠ 0) (hy : y ≠ 0) (h0 : 0 < angle x y)
    (h1 : angle x y < π) :
    ∃ g1 g2 : Fin m → Fin m → ℝ,
      (∀ a b, HasDerivAt (fun t : ℝ => angle (x + t • S a b x) (y + t • S a b y)) (g1 a b) 0) ∧
      (∀ a b, Tendsto (fun t : ℝ => (angle (x + t • S a b x) (y + t • S a b y)
        + angle (x + (-t) • S a b x) (y + (-t) • S a b y) - 2 * angle x y) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (g2 a b))) ∧
      ∑ a, ∑ b, g2 a b = 0 ∧ 0 < ∑ a, ∑ b, g1 a b ^ 2 := by
  have nx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have ux : ‖(‖x‖⁻¹ • x)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm]; field_simp
  have uy : ‖(‖y‖⁻¹ • y)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm]; field_simp
  have scale : ∀ (a b : Fin m) (t : ℝ),
      angle (‖x‖⁻¹ • x + t • S a b (‖x‖⁻¹ • x)) (‖y‖⁻¹ • y + t • S a b (‖y‖⁻¹ • y)) =
      angle (x + t • S a b x) (y + t • S a b y) := by
    intro a b t
    rw [S_smul, S_smul, smul_comm t, smul_comm t, ← smul_add, ← smul_add,
      angle_smul_left_of_pos _ _ (inv_pos.2 nx), angle_smul_right_of_pos _ _ (inv_pos.2 ny)]
  have sc0 : angle (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = angle x y := by
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 nx), angle_smul_right_of_pos _ _ (inv_pos.2 ny)]
  have hin : ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ = cos (angle x y) := by
    rw [← sc0, cos_angle, ux, uy]; simp
  have hlt : ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ ^ 2 < 1 := by
    rw [hin]; have := sin_pos_of_pos_of_lt_pi h0 h1; nlinarith [sin_sq_add_cos_sq (angle x y)]
  obtain ⟨g1, g2, a1, a2, a3, a4⟩ := edge_avg_unit _ _ ux uy hlt
  refine ⟨g1, g2, fun a b => ?_, fun a b => ?_, a3, a4⟩
  · have := a1 a b; simpa only [scale] using this
  · have := a2 a b; simpa only [scale, sc0] using this

/-- the angle in `[0, π/2]` between the lines spanned by `x` and `y` -/
noncomputable def lineAngle {m : ℕ} (x y : E m) : ℝ := min (angle x y) (π - angle x y)

lemma lineAngle_neg {m : ℕ} (x y : E m) : lineAngle x (-y) = lineAngle x y := by
  unfold lineAngle; rw [angle_neg_right, min_comm]; congr 1; ring

lemma lineAngle_nonneg {m : ℕ} (x y : E m) : 0 ≤ lineAngle x y :=
  le_min (angle_nonneg _ _) (by linarith [angle_le_pi x y])

lemma lineAngle_le {m : ℕ} (x y : E m) : lineAngle x y ≤ π / 2 := by
  unfold lineAngle; rcases le_total (angle x y) (π / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- two nonzero vectors span the same line iff the angle of the lines is `0` -/
lemma lineAngle_eq_zero {m : ℕ} {x y : E m} (hx : x ≠ 0) :
    lineAngle x y = 0 ↔ ∃ r : ℝ, r ≠ 0 ∧ y = r • x := by
  constructor
  · intro h
    rcases min_choice (angle x y) (π - angle x y) with h' | h'
    · rw [lineAngle, h'] at h
      obtain ⟨-, r, hr, e⟩ := angle_eq_zero_iff.1 h; exact ⟨r, hr.ne', e⟩
    · rw [lineAngle, h'] at h
      obtain ⟨-, r, hr, e⟩ := angle_eq_pi_iff.1 (by linarith : angle x y = π); exact ⟨r, hr.ne, e⟩
  · rintro ⟨r, hr, e⟩
    rcases lt_or_gt_of_ne hr with h | h
    · have : angle x y = π := angle_eq_pi_iff.2 ⟨hx, r, h, e⟩
      rw [lineAngle, this]; simp [pi_pos.le]
    · have : angle x y = 0 := angle_eq_zero_iff.2 ⟨hx, r, h, e⟩
      rw [lineAngle, this]; simp [pi_pos.le]

/-- The hypothesis on the potential `φ` on `(0, π/2]`: near each point it lies below a parabola that
opens downwards and has nonnegative slope there.  Every `C²` function with `φ' ≥ 0` and `φ'' < 0`
has this property (`good_of_deriv`). -/
def Good (φ : ℝ → ℝ) : Prop := ∀ α, 0 < α → α ≤ π / 2 → ∃ s ≥ 0, ∃ κ > 0, ∀ᶠ β in 𝓝 α,
  β ≤ π / 2 → φ β ≤ φ α + s * (β - α) - κ * (β - α) ^ 2

/-- one edge: the averaged second difference of the potential is negative -/
lemma edge_phi {m : ℕ} {φ : ℝ → ℝ} (hφ : Good φ) (x y : E m) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : lineAngle x y ≠ 0) :
    ∃ u : ℝ → ℝ, ∃ l < 0, Tendsto u (𝓝[≠] 0) (𝓝 l) ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      ∑ a, ∑ b, (φ (lineAngle (x + t • S a b x) (y + t • S a b y))
        + φ (lineAngle (x + (-t) • S a b x) (y + (-t) • S a b y)) - 2 * φ (lineAngle x y))
      ≤ t ^ 2 * u t := by
  wlog hle : angle x y ≤ π / 2 generalizing y with H
  · have h1 : angle x (-y) ≤ π / 2 := by rw [angle_neg_right]; linarith [not_le.1 hle]
    have h2 := H (-y) (neg_ne_zero.2 hy) (by rwa [lineAngle_neg]) h1
    have h3 : ∀ (a b : Fin m) (t : ℝ), lineAngle (x + t • S a b x) (-y + t • S a b (-y)) =
        lineAngle (x + t • S a b x) (y + t • S a b y) := by
      intro a b t
      have : -y + t • S a b (-y) = -(y + t • S a b y) := by
        have : S a b (-y) = -S a b y := by simpa using S_smul a b (-1) y
        rw [this, smul_neg, neg_add]
      rw [this, lineAngle_neg]
    simpa only [h3, lineAngle_neg] using h2
  set α := angle x y with hα
  have hLA : lineAngle x y = α := min_eq_left (by linarith)
  rw [hLA] at h ⊢
  have hα0 : 0 < α := lt_of_le_of_ne (angle_nonneg _ _) (Ne.symm h)
  obtain ⟨s, hs, κ, hκ, hb⟩ := hφ α hα0 hle
  obtain ⟨g1, g2, d1, d2, z, pos⟩ := edge_avg x y hx hy hα0 (by linarith [pi_pos])
  set g : Fin m → Fin m → ℝ → ℝ := fun a b t => angle (x + t • S a b x) (y + t • S a b y) with hg
  have g0 : ∀ a b, g a b 0 = α := fun a b => by simp [hg, hα]
  -- barrier
  have bar : ∀ a b, ∀ᶠ t in 𝓝 (0:ℝ), φ (lineAngle (x + t • S a b x) (y + t • S a b y)) ≤
      φ α + s * (g a b t - α) - κ * (g a b t - α) ^ 2 := by
    intro a b
    have hc : Tendsto (g a b) (𝓝 0) (𝓝 α) := by
      have := (d1 a b).continuousAt.tendsto; rwa [show angle (x + (0:ℝ) • S a b x) (y + (0:ℝ) • S a b y) = α from g0 a b] at this
    have hc' : Tendsto (fun t => π - g a b t) (𝓝 0) (𝓝 (π - α)) := hc.const_sub π
    rcases lt_or_eq_of_le hle with hlt | heq
    · filter_upwards [hc.eventually hb, hc.eventually (gt_mem_nhds hlt)] with t h1 h2
      have : lineAngle (x + t • S a b x) (y + t • S a b y) = g a b t := min_eq_left (by change g a b t ≤ π - g a b t; linarith)
      rw [this]; exact h1 h2.le
    · rw [show π - α = α by linarith] at hc'
      filter_upwards [hc.eventually hb, hc'.eventually hb] with t h1 h2
      rcases le_total (g a b t) (π / 2) with h3 | h3
      · have : lineAngle (x + t • S a b x) (y + t • S a b y) = g a b t := min_eq_left (by change g a b t ≤ π - g a b t; linarith)
        rw [this]; exact h1 h3
      · have : lineAngle (x + t • S a b x) (y + t • S a b y) = π - g a b t := min_eq_right (by change π - g a b t ≤ g a b t; linarith)
        rw [this]
        have h4 := h2 (by linarith)
        have h5 : s * (π - g a b t - α) ≤ s * (g a b t - α) := mul_le_mul_of_nonneg_left (by linarith) hs
        have h6 : (π - g a b t - α) ^ 2 = (g a b t - α) ^ 2 := by rw [heq]; ring
        rw [h6] at h4; linarith
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hneg' : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hneg.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
  refine ⟨fun t => ∑ a, ∑ b, (s * ((g a b t + g a b (-t) - 2 * α) / t ^ 2)
      - κ * ((t⁻¹ * (g a b t - α)) ^ 2 + ((-t)⁻¹ * (g a b (-t) - α)) ^ 2)),
    ∑ a, ∑ b, (s * g2 a b - κ * (g1 a b ^ 2 + g1 a b ^ 2)), ?_, ?_, ?_⟩
  · have : ∑ a, ∑ b, (s * g2 a b - κ * (g1 a b ^ 2 + g1 a b ^ 2)) =
        s * ∑ a, ∑ b, g2 a b - 2 * κ * ∑ a, ∑ b, g1 a b ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this, z]; nlinarith
  · refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    have sl : Tendsto (fun t => t⁻¹ * (g a b t - α)) (𝓝[≠] 0) (𝓝 (g1 a b)) := by
      have := hasDerivAt_iff_tendsto_slope_zero.1 (d1 a b)
      simp only [zero_add, smul_eq_mul, zero_smul, add_zero] at this
      exact this
    exact ((d2 a b).const_mul s).sub (((sl.pow 2).add ((sl.comp hneg').pow 2)).const_mul κ)
  · have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, φ (lineAngle (x + t • S a b x) (y + t • S a b y)) ≤
        φ α + s * (g a b t - α) - κ * (g a b t - α) ^ 2 :=
      eventually_all.2 fun a => eventually_all.2 fun b => bar a b
    filter_upwards [nhdsWithin_le_nhds all, nhdsWithin_le_nhds (hneg.eventually all),
      self_mem_nhdsWithin] with t h1 h2 ht
    have ht' : t ≠ 0 := ht
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : t ^ 2 * (s * ((g a b t + g a b (-t) - 2 * α) / t ^ 2)
      - κ * ((t⁻¹ * (g a b t - α)) ^ 2 + ((-t)⁻¹ * (g a b (-t) - α)) ^ 2)) =
      s * (g a b t + g a b (-t) - 2 * α) - κ * ((g a b t - α) ^ 2 + (g a b (-t) - α) ^ 2) := by
      field_simp
    rw [e]; have := h1 a b; have := h2 a b; linarith

/-! ### Networks -/

/-- energy of a network of lines: node `i` carries the line spanned by the nonzero vector `x i`
(every edge is counted twice) -/
noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (φ : ℝ → ℝ) {m : ℕ} (x : V → E m) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then w i j * φ (lineAngle (x i) (x j)) else 0

/-- **Main theorem.**  Lines through the origin in `ℝ^m`, any `m`, any finite connected graph, any positive
weights: every local minimum of the energy is consensus. -/
theorem lines_consensus {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j) {φ : ℝ → ℝ} (hφ : Good φ)
    {m : ℕ} (x : V → E m) (hx : ∀ i, x i ≠ 0) (hmin : IsLocalMin (energy G w φ) x) :
    ∀ i j, lineAngle (x i) (x j) = 0 := by
  by_contra hcon
  -- some edge joins two different lines
  have hedge : ∃ i j, G.Adj i j ∧ lineAngle (x i) (x j) ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hcon
    intro i j
    obtain ⟨p⟩ := hG.preconnected i j
    induction p with
    | nil => exact (lineAngle_eq_zero (hx _)).2 ⟨1, one_ne_zero, by simp⟩
    | cons hadj _ ih =>
      obtain ⟨r, hr, e⟩ := (lineAngle_eq_zero (hx _)).1 (hno _ _ hadj)
      obtain ⟨r', hr', e'⟩ := (lineAngle_eq_zero (hx _)).1 ih
      exact (lineAngle_eq_zero (hx _)).2 ⟨r' * r, mul_ne_zero hr' hr, by rw [e', e, smul_smul]⟩
  obtain ⟨i0, j0, hadj0, hne0⟩ := hedge
  let T : V → V → Fin m → Fin m → ℝ → ℝ := fun i j a b t =>
    if G.Adj i j then w i j * φ (lineAngle (x i + t • S a b (x i)) (x j + t • S a b (x j))) else 0
  let T0 : V → V → ℝ := fun i j => if G.Adj i j then w i j * φ (lineAngle (x i) (x j)) else 0
  have claim : ∀ i j, ∃ u : ℝ → ℝ, ∃ l : ℝ, l ≤ 0 ∧ (i = i0 → j = j0 → l < 0) ∧
      Tendsto u (𝓝[≠] 0) (𝓝 l) ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      ∑ a, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) ≤ t ^ 2 * u t := by
    intro i j
    by_cases hadj : G.Adj i j
    · by_cases hz : lineAngle (x i) (x j) = 0
      · refine ⟨fun _ => 0, 0, le_rfl, fun hi hj => absurd (hi ▸ hj ▸ hz) (by subst hi; subst hj; exact fun _ => hne0 hz), tendsto_const_nhds, ?_⟩
        obtain ⟨r, hr, e⟩ := (lineAngle_eq_zero (hx i)).1 hz
        have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, x i + t • S a b (x i) ≠ 0 ∧ x i + (-t) • S a b (x i) ≠ 0 := by
          refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
          have c1 : Continuous fun t : ℝ => x i + t • S a b (x i) := by fun_prop
          have c2 : Continuous fun t : ℝ => x i + (-t) • S a b (x i) := by fun_prop
          exact (c1.continuousAt.eventually_ne (by simpa using hx i)).and
            (c2.continuousAt.eventually_ne (by simpa using hx i))
        filter_upwards [nhdsWithin_le_nhds near] with t ht
        have zero : ∀ (a b : Fin m) (t : ℝ), x i + t • S a b (x i) ≠ 0 →
            lineAngle (x i + t • S a b (x i)) (x j + t • S a b (x j)) = 0 := by
          intro a b t h
          refine (lineAngle_eq_zero h).2 ⟨r, hr, ?_⟩
          rw [e, S_smul, smul_comm t, smul_add]
        have : ∀ a b, T i j a b t + T i j a b (-t) - 2 * T0 i j = 0 := by
          intro a b
          simp only [T, T0, hadj, if_true]
          rw [zero a b t (ht a b).1, zero a b (-t) (ht a b).2, hz]; ring
        simp [this]
      · obtain ⟨u, l, hl, hu, hev⟩ := edge_phi hφ (x i) (x j) (hx i) (hx j) hz
        have hwp := hw i j hadj
        refine ⟨fun t => w i j * u t, w i j * l, by nlinarith, fun _ _ => by nlinarith, hu.const_mul _, ?_⟩
        filter_upwards [hev] with t ht
        have : ∑ a, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) = w i j * ∑ a, ∑ b,
            (φ (lineAngle (x i + t • S a b (x i)) (x j + t • S a b (x j)))
            + φ (lineAngle (x i + (-t) • S a b (x i)) (x j + (-t) • S a b (x j)))
            - 2 * φ (lineAngle (x i) (x j))) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [T, T0, hadj, if_true]; ring
        rw [this]
        calc _ ≤ w i j * (t ^ 2 * u t) := mul_le_mul_of_nonneg_left ht hwp.le
          _ = _ := by ring
    · refine ⟨fun _ => 0, 0, le_rfl, fun hi hj => absurd (hi ▸ hj ▸ hadj0) (by subst hi; subst hj; exact fun _ => hadj hadj0), tendsto_const_nhds, ?_⟩
      filter_upwards with t
      simp [T, T0, hadj]
  choose u l hl hl0 hu hev using claim
  have hsum : Tendsto (fun t => ∑ i, ∑ j, u i j t) (𝓝[≠] 0) (𝓝 (∑ i, ∑ j, l i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hu i j
  have hneg : ∑ i, ∑ j, l i j < 0 := by
    refine Finset.sum_neg' (fun i _ => Finset.sum_nonpos fun j _ => hl i j) ⟨i0, mem_univ _, ?_⟩
    exact Finset.sum_neg' (fun j _ => hl i0 j) ⟨j0, mem_univ _, hl0 i0 j0 rfl rfl⟩
  -- the energy does not decrease along any of the straight motions
  have path : ∀ a b, ∀ᶠ t in 𝓝 (0:ℝ),
      energy G w φ x ≤ energy G w φ (fun i => x i + t • S a b (x i)) := by
    intro a b
    have c : Continuous fun t : ℝ => (fun i => x i + t • S a b (x i) : V → E m) := by
      refine continuous_pi fun i => ?_; fun_prop
    have h0 : (fun i => x i + (0:ℝ) • S a b (x i)) = x := by funext i; simp
    have := c.continuousAt (x := (0:ℝ)).tendsto
    simp only [h0] at this
    exact this.eventually hmin
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have pathall : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b,
      energy G w φ x ≤ energy G w φ (fun i => x i + t • S a b (x i)) :=
    eventually_all.2 fun a => eventually_all.2 fun b => path a b
  have evall : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j,
      ∑ a, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) ≤ t ^ 2 * u i j t :=
    eventually_all.2 fun i => eventually_all.2 fun j => hev i j
  have pa1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ a b,
      energy G w φ x ≤ energy G w φ (fun i => x i + t • S a b (x i)) := nhdsWithin_le_nhds pathall
  have pa2 : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ a b,
      energy G w φ x ≤ energy G w φ (fun i => x i + (-t) • S a b (x i)) :=
    nhdsWithin_le_nhds (hn.eventually pathall)
  have pa3 : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (pa1.and (pa2.and (evall.and
    ((hsum.eventually (gt_mem_nhds hneg)).and pa3)))).exists
  have ht : t ≠ 0 := h5
  have t2 : 0 < t ^ 2 := by positivity
  have lower : 0 ≤ ∑ a, ∑ b, ∑ i, ∑ j, (T i j a b t + T i j a b (-t) - 2 * T0 i j) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    have e : ∑ i, ∑ j, (T i j a b t + T i j a b (-t) - 2 * T0 i j) =
        energy G w φ (fun i => x i + t • S a b (x i)) + energy G w φ (fun i => x i + (-t) • S a b (x i))
        - 2 * energy G w φ x := by
      simp only [energy, T, T0, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]; have := h1 a b; have := h2 a b; linarith
  have swap : ∑ a, ∑ b, ∑ i, ∑ j, (T i j a b t + T i j a b (-t) - 2 * T0 i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) := by
    have s1 : ∀ a, ∑ b, ∑ i, ∑ j, (T i j a b t + T i j a b (-t) - 2 * T0 i j) =
        ∑ i, ∑ j, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) := by
      intro a; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp only [s1]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [swap] at lower
  have upper : ∑ i, ∑ j, ∑ a, ∑ b, (T i j a b t + T i j a b (-t) - 2 * T0 i j) ≤
      t ^ 2 * ∑ i, ∑ j, u i j t := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j
  nlinarith

/-! ### Which potentials are covered -/

/-- The law "turn towards each neighbour with speed `1 - θ/π`": the potential `θ (2π - θ)`,
where `θ = 2 α` is the relative rotation angle. -/
lemma good_quadratic : Good (fun α => (2 * α) * (2 * π - 2 * α)) := by
  intro α _ h1
  refine ⟨4 * π - 8 * α, by linarith, 4, by norm_num, Eventually.of_forall fun β _ => le_of_eq ?_⟩
  ring

/-- twice differentiable potentials with `φ' ≥ 0` and `φ'' < 0` on `(0, π/2]` -/
lemma good_of_deriv {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ α, 0 < α → α ≤ π / 2 → ∀ᶠ β in 𝓝 α, HasDerivAt φ (φ' β) β)
    (h2 : ∀ α, 0 < α → α ≤ π / 2 → HasDerivAt φ' (φ'' α) α)
    (h3 : ∀ α, 0 < α → α ≤ π / 2 → φ'' α < 0) (h4 : ∀ α, 0 < α → α ≤ π / 2 → 0 ≤ φ' α) :
    Good φ := by
  intro α a0 a1
  have hd := h3 α a0 a1
  refine ⟨φ' α, h4 α a0 a1, -(φ'' α) / 4, by linarith, ?_⟩
  have slope : ∀ᶠ β in 𝓝[≠] α, (φ' β - φ' α) / (β - α) < φ'' α / 2 := by
    have := (hasDerivAt_iff_tendsto_slope.1 (h2 α a0 a1)).eventually
      (gt_mem_nhds (show φ'' α < φ'' α / 2 by linarith))
    filter_upwards [this] with β hβ
    rwa [slope_def_field] at hβ
  rw [eventually_nhdsWithin_iff] at slope
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((h1 α a0 a1).and slope)
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun β hβ _ => ?_⟩
  set h : ℝ → ℝ := fun b => φ b - φ' α * (b - α) + -(φ'' α) / 4 * (b - α) ^ 2 with hh
  have hder : ∀ b, dist b α < ε →
      HasDerivAt h (φ' b - φ' α - φ'' α / 2 * (b - α)) b := by
    intro b hb
    have e1 := (hball hb).1
    have e2 : HasDerivAt (fun b => φ' α * (b - α)) (φ' α * 1) b :=
      ((hasDerivAt_id b).sub_const α).const_mul _
    have e3 : HasDerivAt (fun b => -(φ'' α) / 4 * (b - α) ^ 2) (-(φ'' α) / 4 * (2 * (b - α))) b := by
      simpa using (((hasDerivAt_id b).sub_const α).pow 2).const_mul (-(φ'' α) / 4)
    convert (e1.sub e2).add e3 using 1; ring
  have hα : h α = φ α := by simp [hh]
  suffices h β ≤ h α by rw [hα] at this; simp only [hh] at this; linarith
  rw [Real.dist_eq] at hβ
  rcases lt_trichotomy β α with hlt | heq | hgt
  · have near : ∀ b ∈ Set.Icc β α, dist b α < ε := by
      intro b hb; rw [Real.dist_eq, abs_of_nonpos (by linarith [hb.2])]
      rw [abs_of_neg (by linarith)] at hβ; linarith [hb.1]
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope h _ hlt
      (fun b hb => (hder b (near b hb)).continuousAt.continuousWithinAt)
      (fun b hb => hder b (near b ⟨hb.1.le, hb.2.le⟩))
    have s1 := (hball (near ξ ⟨hξ.1.le, hξ.2.le⟩)).2 hξ.2.ne
    have neg : ξ - α < 0 := by linarith [hξ.2]
    rw [div_lt_iff_of_neg neg] at s1
    rw [eq_div_iff (by linarith)] at e
    nlinarith
  · rw [heq]
  · have near : ∀ b ∈ Set.Icc α β, dist b α < ε := by
      intro b hb; rw [Real.dist_eq, abs_of_nonneg (by linarith [hb.1])]
      rw [abs_of_pos (by linarith)] at hβ; linarith [hb.2]
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope h _ hgt
      (fun b hb => (hder b (near b hb)).continuousAt.continuousWithinAt)
      (fun b hb => hder b (near b ⟨hb.1.le, hb.2.le⟩))
    have s1 := (hball (near ξ ⟨hξ.1.le, hξ.2.le⟩)).2 hξ.1.ne'
    have pos : 0 < ξ - α := by linarith [hξ.1]
    rw [div_lt_iff₀ pos] at s1
    rw [eq_div_iff (by linarith)] at e
    nlinarith

/-- the power losses `θ ^ p` with `0 < p < 1`, where `θ = 2 α` -/
lemma good_rpow {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Good (fun α => (2 * α) ^ p) := by
  have key : ∀ q α : ℝ, 0 < α →
      HasDerivAt (fun β : ℝ => (2 * β) ^ q) (2 * q * (2 * α) ^ (q - 1)) α := by
    intro q α hα
    have := ((hasDerivAt_id α).const_mul 2).rpow_const (p := q) (Or.inl (by simpa using hα.ne'))
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  refine good_of_deriv (φ' := fun β => 2 * p * (2 * β) ^ (p - 1))
    (φ'' := fun α => 2 * p * (2 * (p - 1) * (2 * α) ^ (p - 1 - 1))) ?_ ?_ ?_ ?_
  · intro α a0 _
    filter_upwards [lt_mem_nhds a0] with β hβ using key p β hβ
  · intro α a0 _; exact (key (p - 1) α a0).const_mul _
  · intro α a0 _
    have : 0 < (2 * α) ^ (p - 1 - 1) := rpow_pos_of_pos (by linarith) _
    have h2 : 2 * (p - 1) * (2 * α) ^ (p - 1 - 1) < 0 := by nlinarith
    show 2 * p * (2 * (p - 1) * (2 * α) ^ (p - 1 - 1)) < 0
    nlinarith
  · intro α a0 _
    have : 0 < (2 * α) ^ (p - 1) := rpow_pos_of_pos (by linarith) _
    show 0 ≤ 2 * p * (2 * α) ^ (p - 1)
    positivity

/-! ### Rotation matrices -/

/-- the rotation matrix of a quaternion `q = (q0, q1, q2, q3)` -/
def rot (q : E 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
     2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
     2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

lemma norm_sq_four (q : E 4) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]

/-- the rotation matrix of a unit quaternion is in `SO(3)` -/
lemma rot_mem {q : E 4} (hq : ‖q‖ = 1) : rot q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← norm_sq_four, hq]; norm_num
  have h2 : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 = 1 := by rw [h]; norm_num
  have h3 : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 3 = 1 := by rw [h]; norm_num
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination h2
  · simp only [rot, Matrix.det_fin_three]
    simp
    linear_combination h3

/-- the angle of the relative rotation `Mᵀ N` -/
noncomputable def rotAngle (M N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  arccos (((M.transpose * N).trace - 1) / 2)

lemma rotAngle_rot {p q : E 4} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    rotAngle (rot p) (rot q) = 2 * lineAngle p q := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← norm_sq_four, hp]; norm_num
  have h2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← norm_sq_four, hq]; norm_num
  have hin : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by
    simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]
  have tr : ((rot p).transpose * rot q).trace = 4 * (inner ℝ p q) ^ 2 - 1 := by
    rw [hin]
    simp [rot, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (-(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)) * h1 - h2
  have hc : cos (angle p q) = inner ℝ p q := by rw [cos_angle, hp, hq]; simp
  have hcos : ((rot p).transpose * rot q).trace = 1 + 2 * cos (2 * angle p q) := by
    rw [tr, ← hc, cos_two_mul]; ring
  rw [rotAngle, hcos, show (1 + 2 * cos (2 * angle p q) - 1) / 2 = cos (2 * angle p q) by ring]
  have a0 := angle_nonneg p q
  have a1 := angle_le_pi p q
  rcases le_total (angle p q) (π / 2) with h | h
  · rw [arccos_cos (by linarith) (by linarith), lineAngle, min_eq_left (by linarith)]
  · rw [← cos_two_pi_sub, arccos_cos (by linarith) (by linarith), lineAngle, min_eq_right (by linarith)]
    ring

lemma rot_smul (r : ℝ) (q : E 4) : rot (r • q) = (r ^ 2) • rot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> ring

lemma continuous_rot : Continuous rot := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

/-- the rank one relations of the symmetric matrix `4 q qᵀ`, from orthogonality and cofactors -/
lemma rank_one {a b c d e f g h k : ℝ}
    (r00 : a^2 + b^2 + c^2 - 1 = 0)
    (r01 : a*d + b*e + c*f = 0)
    (r02 : a*g + b*h + c*k = 0)
    (r11 : d^2 + e^2 + f^2 - 1 = 0)
    (r12 : d*g + e*h + f*k = 0)
    (r22 : g^2 + h^2 + k^2 - 1 = 0)
    (c00 : a^2 + d^2 + g^2 - 1 = 0)
    (c01 : a*b + d*e + g*h = 0)
    (c02 : a*c + d*f + g*k = 0)
    (c11 : b^2 + e^2 + h^2 - 1 = 0)
    (c12 : b*c + e*f + h*k = 0)
    (_c22 : c^2 + f^2 + k^2 - 1 = 0)
    (a00 : -a + e*k - f*h = 0)
    (a01 : -b*k + c*h - d = 0)
    (a02 : b*f - c*e - g = 0)
    (a10 : -b - d*k + f*g = 0)
    (a11 : a*k - c*g - e = 0)
    (a12 : -a*f + c*d - h = 0)
    (a20 : -c + d*h - e*g = 0)
    (a21 : -a*h + b*g - f = 0)
    (a22 : a*e - b*d - k = 0) :
    (-f + h) * (-f + h) = (a + e + k + 1) * (a - e - k + 1) ∧
    (-f + h) * (c - g) = (a + e + k + 1) * (b + d) ∧
    (-f + h) * (-b + d) = (a + e + k + 1) * (c + g) ∧
    (c - g) * (c - g) = (a + e + k + 1) * (-a + e - k + 1) ∧
    (c - g) * (-b + d) = (a + e + k + 1) * (f + h) ∧
    (-b + d) * (-b + d) = (a + e + k + 1) * (-a - e + k + 1) ∧
    (-f + h) * (-f + h) = (a - e - k + 1) * (a + e + k + 1) ∧
    (-f + h) * (b + d) = (a - e - k + 1) * (c - g) ∧
    (-f + h) * (c + g) = (a - e - k + 1) * (-b + d) ∧
    (b + d) * (b + d) = (a - e - k + 1) * (-a + e - k + 1) ∧
    (b + d) * (c + g) = (a - e - k + 1) * (f + h) ∧
    (c + g) * (c + g) = (a - e - k + 1) * (-a - e + k + 1) ∧
    (c - g) * (c - g) = (-a + e - k + 1) * (a + e + k + 1) ∧
    (c - g) * (b + d) = (-a + e - k + 1) * (-f + h) ∧
    (c - g) * (f + h) = (-a + e - k + 1) * (-b + d) ∧
    (b + d) * (b + d) = (-a + e - k + 1) * (a - e - k + 1) ∧
    (b + d) * (f + h) = (-a + e - k + 1) * (c + g) ∧
    (f + h) * (f + h) = (-a + e - k + 1) * (-a - e + k + 1) ∧
    (-b + d) * (-b + d) = (-a - e + k + 1) * (a + e + k + 1) ∧
    (-b + d) * (c + g) = (-a - e + k + 1) * (-f + h) ∧
    (-b + d) * (f + h) = (-a - e + k + 1) * (c - g) ∧
    (c + g) * (c + g) = (-a - e + k + 1) * (a - e - k + 1) ∧
    (c + g) * (f + h) = (-a - e + k + 1) * (b + d) ∧
    (f + h) * (f + h) = (-a - e + k + 1) * (-a + e - k + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1)*r11 + (1)*r22 + (-1)*c00 + (2)*a00
  · linear_combination (-1)*r01 + (-1)*c01 + (1)*a01 + (1)*a10
  · linear_combination (-1)*r02 + (-1)*c02 + (1)*a02 + (1)*a20
  · linear_combination (1)*r00 + (1)*r22 + (-1)*c11 + (2)*a11
  · linear_combination (-1)*r12 + (-1)*c12 + (1)*a12 + (1)*a21
  · linear_combination (-1)*r22 + (1)*c00 + (1)*c11 + (2)*a22
  · linear_combination (1)*r11 + (1)*r22 + (-1)*c00 + (2)*a00
  · linear_combination (1)*r02 + (-1)*c02 + (-1)*a02 + (1)*a20
  · linear_combination (-1)*r01 + (1)*c01 + (1)*a01 + (-1)*a10
  · linear_combination (-1)*r22 + (1)*c00 + (1)*c11 + (-2)*a22
  · linear_combination (1)*r12 + (1)*c12 + (1)*a12 + (1)*a21
  · linear_combination (1)*r00 + (1)*r22 + (-1)*c11 + (-2)*a11
  · linear_combination (1)*r00 + (1)*r22 + (-1)*c11 + (2)*a11
  · linear_combination (-1)*r12 + (1)*c12 + (1)*a12 + (-1)*a21
  · linear_combination (1)*r01 + (-1)*c01 + (1)*a01 + (-1)*a10
  · linear_combination (-1)*r22 + (1)*c00 + (1)*c11 + (-2)*a22
  · linear_combination (1)*r02 + (1)*c02 + (1)*a02 + (1)*a20
  · linear_combination (1)*r11 + (1)*r22 + (-1)*c00 + (-2)*a00
  · linear_combination (-1)*r22 + (1)*c00 + (1)*c11 + (2)*a22
  · linear_combination (1)*r12 + (-1)*c12 + (1)*a12 + (-1)*a21
  · linear_combination (-1)*r02 + (1)*c02 + (-1)*a02 + (1)*a20
  · linear_combination (1)*r00 + (1)*r22 + (-1)*c11 + (-2)*a11
  · linear_combination (1)*r01 + (1)*c01 + (1)*a01 + (1)*a10
  · linear_combination (1)*r11 + (1)*r22 + (-1)*c00 + (-2)*a00

/-- rank one relations, written with indices -/
lemma rank_one_index {p0 p1 p2 p3 u v w x y z : ℝ}
    (k011 : u * u = p0 * p1)
    (k012 : u * v = p0 * x)
    (k013 : u * w = p0 * y)
    (k022 : v * v = p0 * p2)
    (k023 : v * w = p0 * z)
    (k033 : w * w = p0 * p3)
    (k100 : u * u = p1 * p0)
    (k102 : u * x = p1 * v)
    (k103 : u * y = p1 * w)
    (k122 : x * x = p1 * p2)
    (k123 : x * y = p1 * z)
    (k133 : y * y = p1 * p3)
    (k200 : v * v = p2 * p0)
    (k201 : v * x = p2 * u)
    (k203 : v * z = p2 * w)
    (k211 : x * x = p2 * p1)
    (k213 : x * z = p2 * y)
    (k233 : z * z = p2 * p3)
    (k300 : w * w = p3 * p0)
    (k301 : w * y = p3 * u)
    (k302 : w * z = p3 * v)
    (k311 : y * y = p3 * p1)
    (k312 : y * z = p3 * x)
    (k322 : z * z = p3 * p2) :
    ∀ i a b : Fin 4, (!![p0, u, v, w; u, p1, x, y; v, x, p2, z; w, y, z, p3] : Matrix (Fin 4) (Fin 4) ℝ) i a *
      (!![p0, u, v, w; u, p1, x, y; v, x, p2, z; w, y, z, p3] : Matrix (Fin 4) (Fin 4) ℝ) i b =
      (!![p0, u, v, w; u, p1, x, y; v, x, p2, z; w, y, z, p3] : Matrix (Fin 4) (Fin 4) ℝ) i i *
      (!![p0, u, v, w; u, p1, x, y; v, x, p2, z; w, y, z, p3] : Matrix (Fin 4) (Fin 4) ℝ) a b := by
  intro i a b
  fin_cases i <;> fin_cases a <;> fin_cases b
  · show p0 * p0 = p0 * p0; ring
  · show p0 * u = p0 * u; ring
  · show p0 * v = p0 * v; ring
  · show p0 * w = p0 * w; ring
  · show u * p0 = p0 * u; ring
  · show u * u = p0 * p1; linear_combination k011
  · show u * v = p0 * x; linear_combination k012
  · show u * w = p0 * y; linear_combination k013
  · show v * p0 = p0 * v; ring
  · show v * u = p0 * x; linear_combination k012
  · show v * v = p0 * p2; linear_combination k022
  · show v * w = p0 * z; linear_combination k023
  · show w * p0 = p0 * w; ring
  · show w * u = p0 * y; linear_combination k013
  · show w * v = p0 * z; linear_combination k023
  · show w * w = p0 * p3; linear_combination k033
  · show u * u = p1 * p0; linear_combination k100
  · show u * p1 = p1 * u; ring
  · show u * x = p1 * v; linear_combination k102
  · show u * y = p1 * w; linear_combination k103
  · show p1 * u = p1 * u; ring
  · show p1 * p1 = p1 * p1; ring
  · show p1 * x = p1 * x; ring
  · show p1 * y = p1 * y; ring
  · show x * u = p1 * v; linear_combination k102
  · show x * p1 = p1 * x; ring
  · show x * x = p1 * p2; linear_combination k122
  · show x * y = p1 * z; linear_combination k123
  · show y * u = p1 * w; linear_combination k103
  · show y * p1 = p1 * y; ring
  · show y * x = p1 * z; linear_combination k123
  · show y * y = p1 * p3; linear_combination k133
  · show v * v = p2 * p0; linear_combination k200
  · show v * x = p2 * u; linear_combination k201
  · show v * p2 = p2 * v; ring
  · show v * z = p2 * w; linear_combination k203
  · show x * v = p2 * u; linear_combination k201
  · show x * x = p2 * p1; linear_combination k211
  · show x * p2 = p2 * x; ring
  · show x * z = p2 * y; linear_combination k213
  · show p2 * v = p2 * v; ring
  · show p2 * x = p2 * x; ring
  · show p2 * p2 = p2 * p2; ring
  · show p2 * z = p2 * z; ring
  · show z * v = p2 * w; linear_combination k203
  · show z * x = p2 * y; linear_combination k213
  · show z * p2 = p2 * z; ring
  · show z * z = p2 * p3; linear_combination k233
  · show w * w = p3 * p0; linear_combination k300
  · show w * y = p3 * u; linear_combination k301
  · show w * z = p3 * v; linear_combination k302
  · show w * p3 = p3 * w; ring
  · show y * w = p3 * u; linear_combination k301
  · show y * y = p3 * p1; linear_combination k311
  · show y * z = p3 * x; linear_combination k312
  · show y * p3 = p3 * y; ring
  · show z * w = p3 * v; linear_combination k302
  · show z * y = p3 * x; linear_combination k312
  · show z * z = p3 * p2; linear_combination k322
  · show z * p3 = p3 * z; ring
  · show p3 * w = p3 * w; ring
  · show p3 * y = p3 * y; ring
  · show p3 * z = p3 * z; ring
  · show p3 * p3 = p3 * p3; ring

/-- every rotation matrix comes from a unit quaternion -/
lemma rot_surj {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : E 4, ‖q‖ = 1 ∧ rot q = M := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hM
  obtain ⟨hO, hdet⟩ := hM
  have h1 : M * M.transpose = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO; simpa using this
  have h2 : M.transpose * M = 1 := mul_eq_one_comm.1 h1
  have h3 : M.adjugate = M.transpose := by
    have e : M.adjugate * M = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
    calc M.adjugate = M.adjugate * (M * M.transpose) := by rw [h1, mul_one]
      _ = M.transpose := by rw [← mul_assoc, e, one_mul]
  obtain ⟨a, ha⟩ : ∃ a, a = M 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = M 0 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = M 0 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = M 1 0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ a, a = M 1 1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ a, a = M 1 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ a, a = M 2 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ a, a = M 2 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ a, a = M 2 2 := ⟨_, rfl⟩
  have hME : M = !![a, b, c; d, e, f; g, h, k] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd, he, hf, hg, hh, hk]
  rw [hME] at h1 h2 h3
  have R : ∀ i j, (!![a, b, c; d, e, f; g, h, k] * (!![a, b, c; d, e, f; g, h, k]).transpose) i j
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h1]
  have C : ∀ i j, ((!![a, b, c; d, e, f; g, h, k]).transpose * !![a, b, c; d, e, f; g, h, k]) i j
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h2]
  have A : ∀ i j, (!![a, b, c; d, e, f; g, h, k]).adjugate i j
      = (!![a, b, c; d, e, f; g, h, k]).transpose i j := fun i j => by rw [h3]
  have r00 := R 0 0; have r11 := R 1 1; have r22 := R 2 2
  have r01 := R 0 1; have r02 := R 0 2; have r12 := R 1 2
  have c00 := C 0 0; have c11 := C 1 1; have c22 := C 2 2
  have c01 := C 0 1; have c02 := C 0 2; have c12 := C 1 2
  have a00 := A 0 0; have a01 := A 0 1; have a02 := A 0 2
  have a10 := A 1 0; have a11 := A 1 1; have a12 := A 1 2
  have a20 := A 2 0; have a21 := A 2 1; have a22 := A 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at r00 r11 r22 r01 r02 r12 c00 c11 c22 c01 c02 c12
  simp [Matrix.adjugate_fin_three] at a00 a01 a02 a10 a11 a12 a20 a21 a22
  -- the symmetric matrix `4 q qᵀ`
  obtain ⟨K, hK⟩ : ∃ K : Fin 4 → Fin 4 → ℝ, K = !![1 + a + e + k, h - f, c - g, d - b;
      h - f, 1 + a - e - k, b + d, c + g; c - g, b + d, 1 - a + e - k, f + h;
      d - b, c + g, f + h, 1 - a - e + k] := ⟨_, rfl⟩
  obtain ⟨k011, k012, k013, k022, k023, k033, k100, k102, k103, k122, k123, k133, k200, k201, k203, k211, k213, k233, k300, k301, k302, k311, k312, k322⟩ := rank_one (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (k := k)
    (by linarith [r00]) (by linarith [r01]) (by linarith [r02]) (by linarith [r11]) (by linarith [r12]) (by linarith [r22]) (by linarith [c00]) (by linarith [c01]) (by linarith [c02]) (by linarith [c11]) (by linarith [c12]) (by linarith [c22]) (by linarith [a00]) (by linarith [a01]) (by linarith [a02]) (by linarith [a10]) (by linarith [a11]) (by linarith [a12]) (by linarith [a20]) (by linarith [a21]) (by linarith [a22])
  have rank1 : ∀ i x y, K i x * K i y = K i i * K x y := by
    rw [hK]
    refine rank_one_index (by linear_combination k011) (by linear_combination k012) (by linear_combination k013) (by linear_combination k022) (by linear_combination k023) (by linear_combination k033) (by linear_combination k100) (by linear_combination k102) (by linear_combination k103) (by linear_combination k122) (by linear_combination k123) (by linear_combination k133) (by linear_combination k200) (by linear_combination k201) (by linear_combination k203) (by linear_combination k211) (by linear_combination k213) (by linear_combination k233) (by linear_combination k300) (by linear_combination k301) (by linear_combination k302) (by linear_combination k311) (by linear_combination k312) (by linear_combination k322)
  have tr : K 0 0 + K 1 1 + K 2 2 + K 3 3 = 4 := by simp [hK]; ring
  obtain ⟨i, hi⟩ : ∃ i, 0 < K i i := by
    by_contra hno; push_neg at hno
    linarith [hno 0, hno 1, hno 2, hno 3]
  have hs : 0 < √(K i i) := sqrt_pos.2 hi
  have s2 : √(K i i) ^ 2 = K i i := sq_sqrt hi.le
  let q : E 4 := WithLp.toLp 2 fun x => K i x / (2 * √(K i i))
  have qq : ∀ x y, q x * q y = K x y / 4 := by
    intro x y
    show K i x / (2 * √(K i i)) * (K i y / (2 * √(K i i))) = K x y / 4
    rw [div_mul_div_comm, rank1, show 2 * √(K i i) * (2 * √(K i i)) = 4 * √(K i i) ^ 2 by ring, s2]
    field_simp
  refine ⟨q, ?_, ?_⟩
  · have : ‖q‖ ^ 2 = 1 := by
      rw [norm_sq_four]; simp only [sq, qq]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero).1 this
  · rw [hME]
    ext x y
    fin_cases x <;> fin_cases y <;> simp only [rot, sq, qq] <;> simp [hK] <;> ring

/-- energy of a network of rotation matrices (every edge is counted twice) -/
noncomputable def rotEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (ψ : ℝ → ℝ) (M : V → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then w i j * ψ (rotAngle (M i) (M j)) else 0

/-- rotations given by unit quaternions -/
lemma rotations_consensus_quat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j) {ψ : ℝ → ℝ}
    (hψ : Good (fun α => ψ (2 * α))) (q : V → E 4) (hq : ∀ i, ‖q i‖ = 1)
    (hmin : IsLocalMinOn (rotEnergy G w ψ) {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}
      (fun i => rot (q i))) :
    ∀ i j, rot (q i) = rot (q j) := by
  have hq0 : ∀ i, q i ≠ 0 := fun i h => by have := hq i; rw [h, norm_zero] at this; norm_num at this
  -- normalisation
  let N : (V → E 4) → V → E 4 := fun x i => ‖x i‖⁻¹ • x i
  have Nq : N q = q := by funext i; simp [N, hq i]
  have near : ∀ᶠ x in 𝓝 q, ∀ i, x i ≠ 0 :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_ne (hq0 i)
  have unit : ∀ x : V → E 4, (∀ i, x i ≠ 0) → ∀ i, ‖N x i‖ = 1 := by
    intro x hx i
    have : 0 < ‖x i‖ := norm_pos_iff.2 (hx i)
    simp only [N, norm_smul, norm_inv, norm_norm]; field_simp
  have same : ∀ x : V → E 4, (∀ i, x i ≠ 0) →
      rotEnergy G w ψ (fun i => rot (N x i)) = energy G w (fun α => ψ (2 * α)) x := by
    intro x hx
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : 0 < ‖x i‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hx i))
    have hj : 0 < ‖x j‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hx j))
    have : lineAngle (N x i) (N x j) = lineAngle (x i) (x j) := by
      simp only [lineAngle, N, angle_smul_left_of_pos _ _ hi, angle_smul_right_of_pos _ _ hj]
    simp only [rotAngle_rot (unit x hx i) (unit x hx j), this]
  have cont : ContinuousAt (fun x : V → E 4 => (fun i => rot (N x i))) q := by
    refine continuousAt_pi.2 fun i => continuous_rot.continuousAt.comp ?_
    have ci : ContinuousAt (fun x : V → E 4 => x i) q := (continuous_apply i).continuousAt
    exact (ci.norm.inv₀ (by rw [hq i]; norm_num)).smul ci
  have hlocal : IsLocalMin (energy G w (fun α => ψ (2 * α))) q := by
    have h1 := cont.tendsto
    simp only [Nq] at h1
    have h2 : ∀ᶠ x in 𝓝 q, (fun i => rot (N x i)) ∈
        {M : V → Matrix (Fin 3) (Fin 3) ℝ | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ} := by
      filter_upwards [near] with x hx i using rot_mem (unit x hx i)
    have h3 := (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩).eventually hmin
    filter_upwards [h3, near] with x hx hx0
    have e1 := same x hx0
    have e2 := same q hq0
    simp only [Nq] at e2
    rw [← e1, ← e2]; exact hx
  intro i j
  obtain ⟨r, -, e⟩ := (lineAngle_eq_zero (hq0 i)).1 (lines_consensus G hG w hw hψ q hq0 hlocal i j)
  have hr : r ^ 2 = 1 := by
    have := hq j; rw [e, norm_smul, hq i, mul_one, Real.norm_eq_abs] at this
    rw [← sq_abs, this]; norm_num
  rw [e, rot_smul, hr, one_smul]

/-- **Rotations.**  Let every node of a finite connected graph with positive weights carry a rotation matrix
`M i ∈ SO(3)`, and let `ψ` be a potential of the relative rotation angle `θ ∈ [0, π]` that satisfies the
hypothesis `Good` in the variable `α = θ / 2`.  If the state is a local minimum of the energy among all states
in `SO(3)`, then all rotations are equal. -/
theorem rotations_consensus {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j) {ψ : ℝ → ℝ}
    (hψ : Good (fun α => ψ (2 * α))) (M : V → Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hmin : IsLocalMinOn (rotEnergy G w ψ) {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ} M) :
    ∀ i j, M i = M j := by
  choose q hq hqM using fun i => rot_surj (hM i)
  have e : (fun i => rot (q i)) = M := funext hqM
  intro i j
  rw [← hqM i, ← hqM j]
  exact rotations_consensus_quat G hG w hw hψ q hq (by rw [e]; exact hmin) i j

/-- "Turn towards each neighbour with speed proportional to `1 - θ/π`": the potential `θ (2π - θ)` has no
local minimum on `SO(3)` other than consensus, for every finite connected weighted network. -/
theorem quadratic_law {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j)
    (M : V → Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hmin : IsLocalMinOn (rotEnergy G w (fun θ => θ * (2 * π - θ)))
      {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ} M) : ∀ i j, M i = M j :=
  rotations_consensus G hG w hw good_quadratic M hM hmin

/-- The same for the losses `θ ^ p`, `0 < p < 1`. -/
theorem power_law {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) (M : V → Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hmin : IsLocalMinOn (rotEnergy G w (fun θ => θ ^ p))
      {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ} M) : ∀ i j, M i = M j :=
  rotations_consensus G hG w hw (good_rpow h0 h1) M hM hmin

/-- **Rotation averaging without noise.**  Unknown rotations `Q i`; the exact relative rotations
`Q i * (Q j)ᵀ` are given on the edges of a connected graph.  Every local minimum of the total loss
`∑ w i j * θ ((M i)ᵀ * (Q i * (Q j)ᵀ) * M j) ^ p`, `0 < p < 1`, is the true solution up to one common rotation. -/
theorem rotation_averaging {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V → V → ℝ) (hw : ∀ i j, G.Adj i j → 0 < w i j) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) (Q M : V → Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : ∀ i, Q i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hM : ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hmin : IsLocalMinOn (fun M : V → Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, if G.Adj i j then
        w i j * (arccos ((((M i).transpose * (Q i * (Q j).transpose) * M j).trace - 1) / 2)) ^ p else 0)
      {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ} M) :
    ∃ Y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ i, M i = Q i * Y := by
  have QQ : ∀ i, Q i * (Q i).transpose = 1 := fun i => by
    have := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hQ i)).1
    simpa using this
  have QQ' : ∀ i, (Q i).transpose * Q i = 1 := fun i => mul_eq_one_comm.1 (QQ i)
  have hQt : ∀ i, (Q i).transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    intro i
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by simpa using QQ' i), ?_⟩
    rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.1 (hQ i)).2
  -- in the variable `N i = (Q i)ᵀ * M i` this is the consensus energy
  have en : ∀ N : V → Matrix (Fin 3) (Fin 3) ℝ, (∑ i, ∑ j, if G.Adj i j then
        w i j * (arccos ((((Q i * N i).transpose * (Q i * (Q j).transpose) * (Q j * N j)).trace - 1) / 2)) ^ p
        else 0) = rotEnergy G w (fun θ => θ ^ p) N := by
    intro N
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (Q i * N i).transpose * (Q i * (Q j).transpose) * (Q j * N j) = (N i).transpose * N j := by
      rw [Matrix.transpose_mul]
      calc _ = (N i).transpose * ((Q i).transpose * Q i) * ((Q j).transpose * Q j) * N j := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [QQ', QQ']; simp
    rw [this]; rfl
  have back : ∀ i, Q i * ((Q i).transpose * M i) = M i := fun i => by
    rw [← Matrix.mul_assoc, QQ, one_mul]
  have cont : Continuous (fun N : V → Matrix (Fin 3) (Fin 3) ℝ => fun i => Q i * N i) :=
    continuous_pi fun i => continuous_const.matrix_mul (continuous_apply i)
  have key := power_law G hG w hw h0 h1 (fun i => (Q i).transpose * M i)
    (fun i => mul_mem (hQt i) (hM i)) (by
      have t1 := cont.continuousAt (x := fun i => (Q i).transpose * M i).tendsto
      simp only [back] at t1
      have t2 := (tendsto_nhdsWithin_iff.2 ⟨t1.mono_left (nhdsWithin_le_nhds
        (s := {M | ∀ i, M i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ})), by
          filter_upwards [self_mem_nhdsWithin] with N hN i using mul_mem (hQ i) (hN i)⟩).eventually hmin
      filter_upwards [t2] with N hN
      have e1 := en N
      have e2 := en (fun i => (Q i).transpose * M i)
      simp only [back] at e2
      rw [← e1, ← e2]; exact hN)
  obtain ⟨i0⟩ := hG.nonempty
  exact ⟨(Q i0).transpose * M i0, mul_mem (hQt i0) (hM i0), fun i => by
    have k : (Q i0).transpose * M i0 = (Q i).transpose * M i := key i0 i
    rw [k, back]⟩

#print axioms lines_consensus
#print axioms rotations_consensus
#print axioms quadratic_law
#print axioms power_law
#print axioms rotation_averaging

end RotationSync
