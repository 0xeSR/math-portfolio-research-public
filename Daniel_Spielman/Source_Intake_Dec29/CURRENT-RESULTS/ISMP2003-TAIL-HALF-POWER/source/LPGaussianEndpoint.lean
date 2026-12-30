import LPSourceTail
namespace LPLine
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def gaussianMatrix (v:ℝ≥0) (A₀:AMat I J) : Measure (AMat I J) := Measure.pi fun j=> coordinateGaussian v (A₀ j)
instance (v:ℝ≥0) (A₀:AMat I J) : IsProbabilityMeasure (gaussianMatrix v A₀) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j=> coordinateGaussian v (A₀ j)))

/-- The exact independently perturbed matrix, right-hand side and objective,
with no restrictions on the center. The cardinality and dimension factors are
polynomials and are independent of ε. -/
theorem gaussian_source_half_power (v:ℝ≥0) (hv:v≠0) (A₀:AMat I J) (b₀:V J) (c₀:V I)
    {ε:ℝ} (hε:0<ε) :
    independentLaw (gaussianMatrix v A₀) v b₀ c₀ (sourceEvent ε) ≤
    (Fintype.card (Index I J):ℝ≥0∞) * densityCap v * ENNReal.ofReal (10*Real.sqrt 2*dimFactor I J) * ENNReal.ofReal (Real.sqrt ε) := by
  apply (source_half_power (gaussianMatrix v A₀) v hv b₀ c₀ hε).trans_eq
  have hk : 0≤dimFactor I J := by unfold dimFactor;positivity
  have ha : Real.sqrt (2*(ε*(dimFactor I J)^2))=Real.sqrt 2*Real.sqrt ε*dimFactor I J := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hε.le,Real.sqrt_sq hk]; ring
  rw [ha]
  simp only [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)),ENNReal.ofReal_mul (by positivity : 0≤(4:ℝ)),ENNReal.ofReal_mul (by positivity : 0≤(10:ℝ)),
    ENNReal.ofReal_mul (by positivity : 0≤10*Real.sqrt 2),ENNReal.ofReal_mul (by positivity : 0≤Real.sqrt 2*Real.sqrt ε),
    ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  norm_num <;> ring

#print axioms gaussian_source_half_power
end
end LPLine
