module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Vu.StubbornMomentExchange
public import Vu.StubbornFourierSymmetry
public import Vu.PortSupport

@[expose] public section

/-! Actual signed far-frequency Gaussian/cosine moment inequality. It
specializes the generic Fubini, integrability and conjugate-symmetry
lemmas to the Fourier integral used in the sign-specific averaging proof.
The remaining sinc/grid/class-count upper estimate is separate. -/
namespace Vu.StubbornFarMoment
open MeasureTheory Finset Complex
open scoped BigOperators
noncomputable section

def phaseWeight (a b cutoff θ : ℝ) : ℂ :=
  if cutoff < |θ| then
    Complex.exp (I * (a : ℂ) * (θ : ℂ)) *
      Complex.exp (-(b : ℂ) * (θ : ℂ)^2)
  else 0

theorem phaseWeight_integrable (a b cutoff : ℝ) (hb : 0 < b) :
    Integrable (phaseWeight a b cutoff) := by
  have hb' : 0 < ((b : ℝ) : ℂ).re := by simpa using hb
  have hbase : Integrable (fun θ : ℝ => Complex.exp (I * (a : ℂ) * (θ : ℂ)) *
      Complex.exp (-(b : ℂ) * (θ : ℂ)^2)) := by
    convert integrable_cexp_quadratic hb' (I * (a : ℂ)) 0 using 1
    ext θ
    rw [← Complex.exp_add]
    congr 1
    ring
  have hs : MeasurableSet {θ : ℝ | cutoff < |θ|} :=
    measurableSet_lt measurable_const (_root_.continuous_abs.measurable)
  exact hbase.indicator hs

theorem phaseWeight_measurable (a b cutoff : ℝ) : Measurable (phaseWeight a b cutoff) := by
  change Measurable (Set.indicator {θ : ℝ | cutoff < |θ|}
    (fun θ : ℝ => Complex.exp (I * (a : ℂ) * (θ : ℂ)) *
      Complex.exp (-(b : ℂ) * (θ : ℂ)^2)))
  apply Measurable.indicator
  · fun_prop
  · exact measurableSet_lt measurable_const _root_.continuous_abs.measurable

theorem far_signed_integral_real {n : ℕ} (a b cutoff : ℝ) (z : Fin n → ℝ) :
    (∫ θ : ℝ, phaseWeight a b cutoff θ *
      ∏ i, (Real.cos (z i * θ) : ℂ)).im = 0 := by
  let w : ℝ → ℝ := fun θ => if cutoff < |θ| then
    Real.exp (-b * θ^2) * ∏ i, Real.cos (z i * θ) else 0
  have heven : ∀ θ, w (-θ) = w θ := by
    intro θ
    simp [w, abs_neg, neg_sq, mul_neg, Real.cos_neg]
  have heq : ∀ θ : ℝ, phaseWeight a b cutoff θ *
      ∏ i, (Real.cos (z i * θ) : ℂ) =
        Complex.exp (I * (a : ℂ) * (θ : ℂ)) * (w θ : ℂ) := by
    intro θ
    by_cases h : cutoff < |θ|
    · simp only [phaseWeight, w, h, if_true, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_prod]
      ring
    · simp [phaseWeight, w, h]
  rw [show (∫ θ : ℝ, phaseWeight a b cutoff θ *
       ∏ i, (Real.cos (z i * θ) : ℂ)) =
      (∫ θ : ℝ, Complex.exp (I * (a : ℂ) * (θ : ℂ)) * (w θ : ℂ)) from
        integral_congr_ae (Filter.Eventually.of_forall heq)]
  exact Vu.StubbornFourierSymmetry.even_weight_fourier_real w a heven

variable {n k : ℕ} {E : Fin n → Type*}
variable [∀ i, MeasureSpace (E i)]
variable [∀ i, IsFiniteMeasure (volume : Measure (E i))]

theorem actual_far_signed_moment_bound
    (a b cutoff : ℝ) (hb : 0 < b) (hk : Even k)
    (z : (i : Fin n) → E i → ℝ) (hm : ∀ i, Measurable (z i)) :
    (∫ x : (i : Fin n) → E i,
      ‖∫ θ : ℝ, phaseWeight a b cutoff θ *
        ∏ i, (Real.cos (z i (x i) * θ) : ℂ)‖^k) ≤
      ∫ theta : Fin k → ℝ, (∏ j, ‖phaseWeight a b cutoff (theta j)‖) *
        ∏ i, ‖∫ x : E i, ∏ j, (Real.cos (z i x * theta j) : ℂ)‖ := by
  let f : (i : Fin n) → E i → ℝ → ℂ :=
    fun i x θ => (Real.cos (z i x * θ) : ℂ)
  have hfm : ∀ i, Measurable (fun p : E i × ℝ => f i p.1 p.2) := by
    intro i
    exact Complex.continuous_ofReal.measurable.comp
      (Real.continuous_cos.measurable.comp ((hm i).comp measurable_fst |>.mul measurable_snd))
  have hf1 : ∀ i x θ, ‖f i x θ‖ ≤ 1 := by
    intro i x θ
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hI := Vu.StubbornMomentExchange.bounded_moment_integrable
    (k := k) (phaseWeight a b cutoff) (phaseWeight_integrable a b cutoff hb)
    (phaseWeight_measurable a b cutoff) f hfm hf1
  exact Vu.StubbornMomentExchange.even_signed_moment_bound
    (phaseWeight a b cutoff) f hk
    (fun x => far_signed_integral_real a b cutoff (fun i => z i (x i))) hI

#print axioms phaseWeight_integrable
#print axioms far_signed_integral_real
#print axioms actual_far_signed_moment_bound
end
end Vu.StubbornFarMoment
