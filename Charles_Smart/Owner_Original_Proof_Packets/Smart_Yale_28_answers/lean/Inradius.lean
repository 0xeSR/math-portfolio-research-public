import Mathlib

/-! # The inradius in Feldman–Smart, arXiv 1711.00965, Remark 2.16

There `H(p)² = 2d · exp(∑_{q ∈ ℤ^d, p·q = 0} c q) · |p|²`, where `c q ≤ 0` for `q ≠ 0` are the Fourier coefficients of
`log(1 - (1/d) ∑ cos θ_j)`.  We prove that the largest ball around `0` in `{H ≤ 1}` has the radius
`exp(-z/2)` with `z = log(2d) + c 0`, which is the mean of `log(2d - 2 ∑ cos θ_j)`, the spanning tree constant of `ℤ^d`.
The formula for `H` is taken from the paper.
-/

open Metric Real

namespace Inradius
variable {d : ℕ}

/-- `H(p)²` -/
noncomputable def Hsq (c : (Fin d → ℤ) → ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * d * exp (∑' q : Fin d → ℤ, if ∑ i, p i * q i = 0 then c q else 0) * ‖p‖ ^ 2

/-- a vector that is not orthogonal to any non-zero integer vector -/
lemma exists_generic (hd : 0 < d) : ∃ g : EuclideanSpace ℝ (Fin d), g ≠ 0 ∧
    ∀ q : Fin d → ℤ, ∑ i, g i * q i = 0 → q = 0 := by
  set t := liouvilleNumber ((2 : ℕ) : ℝ) with ht
  have htr : Transcendental ℤ t := transcendental_liouvilleNumber le_rfl
  refine ⟨WithLp.toLp 2 fun i => t ^ (i : ℕ), fun h => ?_, fun q hq => ?_⟩
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) h
    simp at this
  · have h1 : (∑ i : Fin d, Polynomial.monomial (i : ℕ) (q i) : Polynomial ℤ) = 0 := by
      refine (transcendental_iff.1 htr) _ ?_
      rw [map_sum, ← hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.aeval_monomial]; simp [mul_comm]
    funext j
    have h2 := congrArg (fun P : Polynomial ℤ => P.coeff (j : ℕ)) h1
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply] at h2
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at h2
    · simpa using h2
    · intro i _ hij
      exact ite_eq_right fun h => hij (Fin.ext h.symm)

lemma tsum_le (c : (Fin d → ℤ) → ℝ) (hc : ∀ q, q ≠ 0 → c q ≤ 0) (hs : Summable c) (p : EuclideanSpace ℝ (Fin d)) :
    (∑' q : Fin d → ℤ, if ∑ i, p i * q i = 0 then c q else 0) ≤ c 0 := by
  classical
  have h1 : Summable fun q : Fin d → ℤ => if ∑ i, p i * q i = 0 then c q else 0 := by
    refine Summable.of_norm_bounded hs.abs fun q => ?_
    split_ifs
    · exact le_rfl
    · simp
  have h2 : Summable fun q : Fin d → ℤ => if q = 0 then c 0 else 0 := (hasSum_ite_eq 0 (c 0)).summable
  calc _ ≤ ∑' q : Fin d → ℤ, if q = 0 then c 0 else 0 := by
        refine h1.tsum_le_tsum (fun q => ?_) h2
        by_cases hq : q = 0
        · subst hq; simp
        · rw [ite_eq_right hq]; split_ifs
          exacts [hc q hq, le_rfl]
    _ = c 0 := tsum_ite_eq 0 _

/-- **The inradius.** -/
theorem inradius (hd : 0 < d) (c : (Fin d → ℤ) → ℝ) (hc : ∀ q, q ≠ 0 → c q ≤ 0) (hs : Summable c) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ {p | Hsq c p ≤ 1}}
      (exp (-(log (2 * d) + c 0) / 2)) := by
  have hd' : (0:ℝ) < 2 * d := by positivity
  set R := exp (-(log (2 * d) + c 0) / 2) with hR
  have hR0 : 0 < R := exp_pos _
  have hR2 : 2 * d * exp (c 0) * R ^ 2 = 1 := by
    rw [hR, ← exp_natCast_mul, show ((2:ℕ):ℝ) * (-(log (2 * d) + c 0) / 2) = -log (2 * d) + -c 0 by push_cast; ring, exp_add,
      exp_neg, exp_neg, exp_log hd']
    field_simp
  constructor
  · refine ⟨hR0.le, fun p hp => ?_⟩
    have hp' : ‖p‖ ≤ R := by simpa using hp
    show 2 * d * exp _ * ‖p‖ ^ 2 ≤ 1
    calc _ ≤ 2 * d * exp (c 0) * R ^ 2 := by
          gcongr
          exact tsum_le c hc hs p
      _ = 1 := hR2
  · rintro r ⟨hr0, hr⟩
    obtain ⟨g, hg0, hg⟩ := exists_generic hd
    have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
    rcases hr0.eq_or_lt with h | hrpos
    · rw [← h]; exact hR0.le
    let p := (r / ‖g‖) • g
    have hpn : ‖p‖ = r := by
      simp only [p]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
    have h1 : Hsq c p ≤ 1 := hr (by simp [hpn])
    have h2 : (∑' q : Fin d → ℤ, if ∑ i, p i * q i = 0 then c q else 0) = c 0 := by
      classical
      rw [← tsum_ite_eq (0 : Fin d → ℤ) (fun _ => c 0)]
      refine tsum_congr fun q => ?_
      by_cases hq : q = 0
      · subst hq; simp
      · rw [ite_eq_right hq]
        refine ite_eq_right fun h => hq (hg q ?_)
        have h3 : ∑ i, p i * q i = r / ‖g‖ * ∑ i, g i * q i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [p, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h3] at h
        exact (mul_eq_zero.1 h).resolve_left (by positivity)
    unfold Hsq at h1
    rw [h2, hpn, ← hR2] at h1
    have h3 : r ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left h1 (by positivity)
    exact (pow_le_pow_iff_left₀ hr0 hR0.le two_ne_zero).1 h3

end Inradius
#print axioms Inradius.inradius
