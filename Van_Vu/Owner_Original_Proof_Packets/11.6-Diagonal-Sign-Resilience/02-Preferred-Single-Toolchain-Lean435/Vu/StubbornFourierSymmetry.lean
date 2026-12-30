module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential
public import Vu.PortSupport

@[expose] public section

/-! Conjugate symmetry makes the signed far integral real, allowing an
even moment to be expanded before absolute values. -/
namespace Vu.StubbornFourierSymmetry
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section

theorem conjugate_symmetric_integral_real (g : ℝ → ℂ)
    (hg : ∀ θ, g (-θ) = conj (g θ)) :
    (∫ θ : ℝ, g θ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← integral_conj]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding g
  calc
    _ = ∫ θ : ℝ, g (-θ) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      exact (hg θ).symm
    _ = _ := h

theorem even_weight_fourier_real (w : ℝ → ℝ) (a : ℝ)
    (hw : ∀ θ, w (-θ) = w θ) :
    (∫ θ : ℝ, Complex.exp (I * (a : ℂ) * (θ : ℂ)) * (w θ : ℂ)).im = 0 := by
  apply conjugate_symmetric_integral_real
  intro θ
  rw [hw, map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 2
  ring

#print axioms conjugate_symmetric_integral_real
#print axioms even_weight_fourier_real
end
end Vu.StubbornFourierSymmetry
