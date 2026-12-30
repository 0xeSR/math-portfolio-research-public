import SpielmanC24FinalRecovered
import SpielmanC24SingularEmbeddingRecovered
open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal InnerProductSpace
namespace C24Recovered
open SmoothedGaussian DiagonalGap

/-- The reconstructed actual rectangular Gaussian relative singular-value gap bound. -/
theorem conjecture24_small_noise_total_dimension (m n:ℕ) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(σ:ℝ)(hσ:0<σ)(hσ1:σ≤1)(x:ℝ)(hx:1<x) :
    (isotropic (ι:=Fin m×Fin n) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (relativeSingularGap A x) ≤
       33*(m+n+1:ℝ)^7/(σ*Real.sqrt x) := by
  apply small_noise_from_embedding m n _ A hF σ hσ hσ1 x hx
  exact actual_embedding m n

/-- This has exactly the polynomial dependence requested in the small-noise interpretation of C24.
All pairs of distinct positive spectral indices are considered, a superset of adjacent pairs. -/
theorem conjecture24_small_noise (m n:ℕ) (hmn:m≤n) (hn:0<n) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(σ:ℝ)(hσ:0<σ)(hσ1:σ≤1)(x:ℝ)(hx:1<x) :
    (isotropic (ι:=Fin m×Fin n) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (relativeSingularGap A x) ≤
       72171*(n:ℝ)^7/(σ*Real.sqrt x) := by
  have hd : (m+n+1:ℝ)≤3*(n:ℝ) := by
    have hm : (m:ℝ)≤n := by exact_mod_cast hmn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  apply (conjecture24_small_noise_total_dimension m n A hF σ hσ hσ1 x hx).trans
  calc
    _≤33*(3*(n:ℝ))^7/(σ*Real.sqrt x):=by gcongr
    _=_:=by ring

#print axioms conjecture24_small_noise_total_dimension
#print axioms conjecture24_small_noise
#print axioms literal_unrestricted_noise_disproof
end C24Recovered
