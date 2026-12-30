import SpielmanGaussianModel
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
namespace CenteredGaussianSVD

noncomputable def scalarTilt (a x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a*x-a^2/2))

lemma gaussian_scalar_translation (a : ℝ) :
    gaussianReal a 1=(gaussianReal 0 1).withDensity (scalarTilt a) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),gaussianReal_of_var_ne_zero _ (by norm_num)]
  rw [←withDensity_mul _ (by fun_prop) (by unfold scalarTilt; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply,gaussianPDF,gaussianPDFReal,scalarTilt,NNReal.coe_one,mul_one,sub_zero]
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [mul_assoc,←Real.exp_add]
  congr 1
  norm_num <;> ring

/-- Finite products of probability densities are exactly the density of the
product law. The proof checks all measurable rectangles by independence. -/
theorem pi_density {ι : Type*} [Fintype ι] (μ ν : ι→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    [∀ i,IsProbabilityMeasure (ν i)]
    (w : ι→ℝ→ℝ≥0∞) (hw : ∀ i,Measurable (w i)) (he : ∀ i,ν i=(μ i).withDensity (w i)) :
    Measure.pi ν=(Measure.pi μ).withDensity (fun x=>∏ i,w i (x i)) := by
  classical
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),←lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hp : (pi univ S).indicator (fun x : ι→ℝ=>∏ i,w i (x i))=
      (fun x=>∏ i,(S i).indicator (w i) (x i)) := by
    funext x
    by_cases h : x∈pi univ S
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _=>(indicator_of_mem ((mem_pi.mp h) i (Set.mem_univ i)) _).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i,hi⟩ : ∃ i,x i∉S i := by simpa [Set.mem_pi,not_forall] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hp]
  have hX := iIndepFun_pi (μ:=μ) (X:=fun i=>(S i).indicator (w i))
    (fun i=>((hw i).indicator (hS i)).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hX]
  · apply Finset.prod_congr rfl
    intro i _
    rw [←lintegral_map ((hw i).indicator (hS i)) (measurable_pi_apply i),
      (measurePreserving_eval μ i).map_eq,lintegral_indicator (hS i),he,withDensity_apply _ (hS i)]
  · exact fun i=>((hw i).indicator (hS i)).comp (measurable_pi_apply i)

/-- Exact Radon–Nikodym exponential tilt of translated independent
standard-normal entries, expressed in the original product coordinates. -/
theorem actual_product_translation {ι : Type*} [Fintype ι] (a : ι→ℝ) :
    Measure.map (fun x : ι→ℝ=>fun i=>x i+a i)
        (Measure.pi (fun _ : ι=>gaussianReal 0 1)) =
      (Measure.pi (fun _ : ι=>gaussianReal 0 1)).withDensity
        (fun x : ι→ℝ=>ENNReal.ofReal (Real.exp (∑ i : ι, (a i * x i - (a i)^2/2)))) := by
  have hm (i : ι) : (gaussianReal 0 1).map (fun x : ℝ=>x+a i)=gaussianReal (a i) 1 := by
    simp [gaussianReal_map_add_const]
  haveI (i : ι) : SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ=>x+a i)) := by rw [hm]; infer_instance
  rw [show Measure.map (fun x : ι→ℝ=>fun i=>x i+a i) (Measure.pi (fun _ : ι=>gaussianReal 0 1))=
    Measure.pi (fun i=>(gaussianReal 0 1).map (fun x : ℝ=>x+a i)) from
      Measure.pi_map_pi (μ:=fun _ : ι=>gaussianReal 0 1) (f:=fun i (x:ℝ)=>x+a i) (fun _=>by fun_prop)]
  simp_rw [hm]
  rw [pi_density (fun _=>gaussianReal 0 1) (fun i=>gaussianReal (a i) 1) (fun i=>scalarTilt (a i))
    (fun _=>by unfold scalarTilt;fun_prop) (fun i=>gaussian_scalar_translation (a i))]
  congr 1
  funext x
  simp_rw [scalarTilt,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _)]

#print axioms actual_product_translation
end CenteredGaussianSVD
