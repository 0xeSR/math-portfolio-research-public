import Mathlib

/-! # Short key steps of four manuscripts

Each theorem is one step of a proof, not the whole result. -/

open Metric Set

namespace KeySteps

/-! ## `comparison_pointwise` (arXiv 0906.2871, Conjecture 7.2)
The example is a function of `(√(x² + y²), z)` in a solid torus.  Such a function has no strict local maximum. -/

/-- the rotation about the third axis -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2.1, Real.sin θ * p.1 + Real.cos θ * p.2.1, p.2.2)

/-- Let `u` depend only on the distance from the axis and on the height.  In every ball around a point off the axis
there is a different point with the same value.  So `u` has no strict local maximum and no strict local minimum there. -/
theorem no_strict_extremum (a : ℝ → ℝ → ℝ) (u : ℝ × ℝ × ℝ → ℝ) (hu : ∀ p, u p = a (p.1 ^ 2 + p.2.1 ^ 2) p.2.2)
    (p : ℝ × ℝ × ℝ) (hp : 0 < p.1 ^ 2 + p.2.1 ^ 2) (r : ℝ) (hr : 0 < r) : ∃ q, q ≠ p ∧ dist q p < r ∧ u q = u p := by
  have hc : Continuous fun θ => rot θ p := by unfold rot; fun_prop
  have h0 : rot 0 p = p := by simp [rot]
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 r hr
  set θ := min (δ / 2) 1 with hθ
  have hθ0 : 0 < θ := lt_min (by linarith) one_pos
  have hθ1 : θ ≤ 1 := min_le_right _ _
  refine ⟨rot θ p, fun heq => ?_, ?_, ?_⟩
  · have h1 : Real.cos θ * p.1 - Real.sin θ * p.2.1 = p.1 := congrArg Prod.fst heq
    have h2 : Real.sin θ * p.1 + Real.cos θ * p.2.1 = p.2.1 := congrArg (fun q => q.2.1) heq
    have h3 : (Real.cos θ - 1) * (p.1 ^ 2 + p.2.1 ^ 2) = 0 := by linear_combination p.1 * h1 + p.2.1 * h2
    have h4 : Real.cos θ = 1 := by
      have := (mul_eq_zero.1 h3).resolve_right hp.ne'; linarith
    have h5 : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [Real.two_le_pi]) hθ0
    linarith
  · have h1 := h θ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rwa [h0] at h1
  · rw [hu, hu]
    have : (rot θ p).1 ^ 2 + (rot θ p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
      simp only [rot]
      linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [this]; rfl

/-! ## `aronsson_converse` (arXiv 1003.3171)
The step in Lemma 4 that keeps the mixed derivatives: from the inequality at the optimal shift one gets the inequality for
every direction `(q, h)` in one more dimension. -/

/-- `Aq` stands for `A q · q`, `bq` for `b · q`, `c ≥ 0`, `η > 0`. -/
theorem complete_square {Aq bq c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (h : 0 ≤ Aq - bq ^ 2 / (c + η)) (t : ℝ) :
    0 ≤ Aq + 2 * t * bq + (c + η) * t ^ 2 := by
  have hp : 0 < c + η := by linarith
  have h1 : Aq + 2 * t * bq + (c + η) * t ^ 2 = (Aq - bq ^ 2 / (c + η)) + (c + η) * (t + bq / (c + η)) ^ 2 := by
    field_simp; ring
  rw [h1]; positivity

/-- Lemma 3 (i): for a convex function the supremum of the affine minorants at the points `a` is attained at `a = p`. -/
theorem sup_of_minorants {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : E → ℝ) (R : ℝ) (p : E)
    (hp : ‖p‖ ≤ R) (s : E → Set E) (hs : ∀ a, ∀ q ∈ s a, ∀ x, H a + inner ℝ q (x - a) ≤ H x) (hne : (s p).Nonempty) :
    IsGreatest {y | ∃ a q, ‖a‖ ≤ R ∧ q ∈ s a ∧ y = inner ℝ q p + (1 + H a - inner ℝ q a)} (1 + H p) := by
  constructor
  · obtain ⟨q, hq⟩ := hne
    exact ⟨p, q, hp, hq, by ring⟩
  · rintro y ⟨a, q, _, hq, rfl⟩
    have := hs a q hq p
    rw [inner_sub_right] at this; linarith

/-! ## `linear_homogenization_traps` (arXiv 1208.4570)
Lemma 4: the radial function with `h' = -q h/r`, `q = (d-1) a`, is a subsolution also where the matrix is interpolated. -/

/-- `h' ≤ h/r ≤ 1`, and `h' = -(d-1) a h/r` in the region where `t > 0`.  The matrix has the eigenvalue `(1-t) b + t` in
the radial direction and `(1-t) b + t a` in the `d - 1` others. -/
theorem trap_subsolution {d a b t h' y : ℝ} (hd : 1 ≤ d) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ≤ 1)
    (hh : h' ≤ y) (hode : t = 0 ∨ h' = -((d - 1) * a) * y) :
    1 / (d * b) * (((1 - t) * b + t) * h' + (d - 1) * ((1 - t) * b + t * a) * y) ≤ 1 := by
  have h1 : ((1 - t) * b + t) * h' + (d - 1) * ((1 - t) * b + t * a) * y =
      (1 - t) * b * (h' + (d - 1) * y) + t * (h' + (d - 1) * a * y) := by ring
  have h2 : t * (h' + (d - 1) * a * y) = 0 := by
    rcases hode with h | h
    · rw [h]; ring
    · rw [h]; ring
  have h3 : h' + (d - 1) * y ≤ d := by nlinarith
  rw [h1, h2, add_zero, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  calc (1 - t) * b * (h' + (d - 1) * y) ≤ (1 - t) * b * d := by
        apply mul_le_mul_of_nonneg_left h3; exact mul_nonneg (by linarith) hb.le
    _ ≤ 1 * b * d := by gcongr; linarith
    _ = d * b := by ring

/-! ## `tight_images` (arXiv 1006.1741, Question 5.4)
The combination of networks in Lemma 6: the weighted sum of the defects is the defect of one ball. -/

theorem combine {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Finset ι) (α r : ι → ℝ) (h : ι → E)
    (zs z : E) (η : ℝ) (h1 : ∑ i ∈ s, α i = 1) (hgrad : ∑ i ∈ s, α i • (zs - h i) = 0)
    (hmin : ∑ i ∈ s, α i * (‖zs - h i‖ ^ 2 - r i) = -η) :
    ∑ i ∈ s, α i * (‖z - h i‖ ^ 2 - r i) = ‖z - zs‖ ^ 2 - η := by
  have key : ∀ i ∈ s, α i * (‖z - h i‖ ^ 2 - r i) =
      α i * (‖zs - h i‖ ^ 2 - r i) + 2 * inner ℝ (z - zs) (α i • (zs - h i)) + α i * ‖z - zs‖ ^ 2 := by
    intro i _
    have : z - h i = (z - zs) + (zs - h i) := by abel
    rw [this, norm_add_sq_real, inner_smul_right]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, hmin, ← Finset.mul_sum,
    ← inner_sum, hgrad, inner_zero_right, ← Finset.sum_mul, h1]
  ring

/-! ## `answered_by_others` (arXiv 1103.3677, Conjecture 3.4) -/

/-- The upper bound for the exponent in arXiv 2204.06034 is smaller than the conjectured value if `n ≥ 3`, `κ > 1`. -/
theorem hessian_exponent {n κ : ℝ} (hn : 3 ≤ n) (hκ : 1 < κ) : n / ((n - 1) * κ + 1) < 2 / (κ + 1) := by
  rw [div_lt_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

end KeySteps
#print axioms KeySteps.no_strict_extremum
#print axioms KeySteps.complete_square
#print axioms KeySteps.sup_of_minorants
#print axioms KeySteps.trap_subsolution
#print axioms KeySteps.combine
#print axioms KeySteps.hessian_exponent
