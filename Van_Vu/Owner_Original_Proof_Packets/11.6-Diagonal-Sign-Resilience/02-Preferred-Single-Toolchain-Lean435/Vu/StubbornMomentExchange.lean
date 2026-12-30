module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Vu.PortSupport

@[expose] public section

/-!
Finite-product moment exchange: expand the kth power of the signed
Fourier integral before applying absolute values, swap coefficient and
frequency integration, and factor independent coefficient averages.
The theorem explicitly requires joint integrability. In applications the
pointwise Gaussian majorant and finite coefficient probability measures
supply that hypothesis; we do not assume the desired probability bound.
-/
namespace Vu.StubbornMomentExchange
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

variable {n k : ℕ}
variable {E : Fin n → Type*}
variable [∀ i, MeasureSpace (E i)]
variable [∀ i, SigmaFinite (volume : Measure (E i))]

theorem factor_coordinate_averages
    (f : (i : Fin n) → E i → Fin k → ℂ) :
    (∫ z : (i : Fin n) → E i, ∏ j, ∏ i, f i (z i) j) =
      ∏ i, ∫ x : E i, ∏ j, f i x j := by
  simp_rw [Finset.prod_comm (s := (univ : Finset (Fin k))) (t := univ)]
  exact integral_fintype_prod_volume_eq_prod (fun i (x : E i) => ∏ j, f i x j)

theorem signed_product_moment (w : ℝ → ℂ)
    (f : (i : Fin n) → E i → ℝ → ℂ)
    (hI : Integrable
      (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) =>
        ∏ j, (w (p.2 j) * ∏ i, f i (p.1 i) (p.2 j)))) :
    (∫ z : (i : Fin n) → E i,
      (∫ θ : ℝ, w θ * ∏ i, f i (z i) θ)^k) =
      ∫ θ : Fin k → ℝ, (∏ j, w (θ j)) *
        ∏ i, ∫ x : E i, ∏ j, f i x (θ j) := by
  calc
    _ = ∫ z : (i : Fin n) → E i, ∫ θ : Fin k → ℝ,
        ∏ j, (w (θ j) * ∏ i, f i (z i) (θ j)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun θ : ℝ => w θ * ∏ i, f i (z i) θ)).symm
    _ = ∫ θ : Fin k → ℝ, ∫ z : (i : Fin n) → E i,
        ∏ j, (w (θ j) * ∏ i, f i (z i) (θ j)) := by
      apply integral_integral_swap
      exact hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with θ
      calc
        _ = ∫ z : (i : Fin n) → E i, (∏ j, w (θ j)) *
            ∏ j, ∏ i, f i (z i) (θ j) := by
          apply integral_congr_ae
          filter_upwards [] with z
          exact Finset.prod_mul_distrib
        _ = (∏ j, w (θ j)) * ∫ z : (i : Fin n) → E i,
            ∏ j, ∏ i, f i (z i) (θ j) := integral_const_mul _ _
        _ = _ := by rw [factor_coordinate_averages
          (fun i (x : E i) j => f i x (θ j))]


omit [∀ (i : Fin n), SigmaFinite (volume : Measure (E i))] in
theorem bounded_moment_integrable [∀ i, IsFiniteMeasure (volume : Measure (E i))]
    (w : ℝ → ℂ) (hw : Integrable w) (hwm : Measurable w)
    (f : (i : Fin n) → E i → ℝ → ℂ)
    (hfm : ∀ i, Measurable (fun p : E i × ℝ => f i p.1 p.2))
    (hf1 : ∀ i x θ, ‖f i x θ‖ ≤ 1) :
    Integrable (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) =>
      ∏ j, (w (p.2 j) * ∏ i, f i (p.1 i) (p.2 j))) := by
  have hprod : Integrable (fun θ : Fin k → ℝ => ∏ j, ‖w (θ j)‖) :=
    Integrable.fintype_prod (fun j => hw.norm)
  have hdom : Integrable (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) =>
      ∏ j, ‖w (p.2 j)‖) := by
    simpa only [Measure.volume_eq_prod, one_mul] using
      (integrable_const (1:ℝ) : Integrable (fun _ : (i : Fin n) → E i => (1:ℝ))).mul_prod hprod
  have hfreq (j : Fin k) :
      Measurable (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hcoef (i : Fin n) :
      Measurable (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hmeas : Measurable (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) =>
      ∏ j, (w (p.2 j) * ∏ i, f i (p.1 i) (p.2 j))) := by
    apply Finset.measurable_prod
    intro j _
    apply (hwm.comp (hfreq j)).mul
    apply Finset.measurable_prod
    intro i _
    exact (hfm i).comp ((hcoef i).prodMk (hfreq j))
  apply hdom.mono' hmeas.aestronglyMeasurable
  filter_upwards [] with p
  simp only [norm_prod, norm_mul]
  apply prod_le_prod₀ (fun j _ => mul_nonneg (norm_nonneg _) (prod_nonneg (fun i _ => norm_nonneg _)))
  intro j _
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf1 i _ _))


theorem even_real_power (k : ℕ) (hk : Even k) (x : ℂ) (hx : x.im = 0) :
    ((‖x‖^k : ℝ) : ℂ) = x^k := by
  have h : (x.re : ℂ) = x := by
    apply Complex.ext
    · simp
    · simpa using hx.symm
  rw [← h, Complex.norm_real, Real.norm_eq_abs, hk.pow_abs, Complex.ofReal_pow]

theorem even_signed_moment_bound (w : ℝ → ℂ)
    (f : (i : Fin n) → E i → ℝ → ℂ)
    (hk : Even k)
    (hreal : ∀ z : (i : Fin n) → E i,
      (∫ θ : ℝ, w θ * ∏ i, f i (z i) θ).im = 0)
    (hI : Integrable
      (fun p : ((i : Fin n) → E i) × (Fin k → ℝ) =>
        ∏ j, (w (p.2 j) * ∏ i, f i (p.1 i) (p.2 j)))) :
    (∫ z : (i : Fin n) → E i, ‖∫ θ : ℝ, w θ * ∏ i, f i (z i) θ‖^k) ≤
      ∫ θ : Fin k → ℝ, (∏ j, ‖w (θ j)‖) *
        ∏ i, ‖∫ x : E i, ∏ j, f i x (θ j)‖ := by
  let R := fun z : (i : Fin n) → E i => ∫ θ : ℝ, w θ * ∏ i, f i (z i) θ
  have hnonneg : 0 ≤ ∫ z, ‖R z‖^k :=
    integral_nonneg (fun z => pow_nonneg (norm_nonneg _) _)
  have heq : (↑(∫ z, ‖R z‖^k) : ℂ) = ∫ z, R z^k := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with z
    exact even_real_power k hk (R z) (hreal z)
  calc
    _ = ‖∫ z, R z^k‖ := by rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∫ θ : Fin k → ℝ, (∏ j, w (θ j)) * ∏ i,
          ∫ x : E i, ∏ j, f i x (θ j)‖ := by
      rw [show (∫ z, R z^k) = _ from signed_product_moment w f hI]
    _ ≤ ∫ θ : Fin k → ℝ, ‖(∏ j, w (θ j)) * ∏ i,
          ∫ x : E i, ∏ j, f i x (θ j)‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_mul, norm_prod]

#print axioms even_signed_moment_bound

#print axioms bounded_moment_integrable

#print axioms factor_coordinate_averages
#print axioms signed_product_moment
end
end Vu.StubbornMomentExchange
