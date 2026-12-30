import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Smoothed spectral logarithm and finite characteristic derivatives

These check exact real-height differentiation and phase expectation
for any finite multiset of real eigenvalues and fixed finite graph law.
No spectral limit/probability regularity premise.
-/

open scoped BigOperators
namespace Vu.DefectSpectralLogDeriv

noncomputable def logTerm (x eta : ℝ) : ℝ :=
  (1/2:ℝ)*Real.log (x^2+eta^2)

theorem logTerm_deriv (x eta : ℝ) (heta : 0 < eta) :
    HasDerivAt (logTerm x) (eta/(x^2+eta^2)) eta := by
  have ha : HasDerivAt (fun y : ℝ => x^2+y^2) (2*eta) eta := by
    convert (hasDerivAt_pow 2 eta).const_add (x^2) using 1 <;> ring
  have hl := ha.log (by positivity : x^2+eta^2 ≠ 0)
  convert hl.const_mul (1/2:ℝ) using 1 <;> ring

theorem sum_log_deriv {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (eta : ℝ) (heta : 0 < eta) :
    HasDerivAt (fun y => ∑ i ∈ s, logTerm (x i) y)
      (∑ i ∈ s, eta/((x i)^2+eta^2)) eta :=
  HasDerivAt.sum (fun i _ => logTerm_deriv (x i) eta heta)

theorem imaginary_resolvent_term (x eta : ℝ) :
    (((x:ℂ)-(eta:ℂ)*Complex.I)⁻¹).im = eta/(x^2+eta^2) := by
  rw [Complex.inv_im]
  simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, pow_two]

/-- Finite spectral derivative equals the imaginary part of the trace
resolvent, with no normalization needed. -/
theorem sum_log_resolvent_deriv {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (eta : ℝ) (heta : 0 < eta) :
    HasDerivAt (fun y => ∑ i ∈ s, logTerm (x i) y)
      (∑ i ∈ s, (((x i:ℂ)-(eta:ℂ)*Complex.I)⁻¹).im) eta := by
  simpa only [imaginary_resolvent_term] using sum_log_deriv s x eta heta

theorem phase_deriv (f : ℝ → ℝ) (fprime x : ℝ) (c : ℂ)
    (hf : HasDerivAt f fprime x) :
    HasDerivAt (fun y => Complex.exp (c*(f y:ℂ)))
      (c*(fprime:ℂ)*Complex.exp (c*(f x:ℂ))) x := by
  convert (hf.ofReal_comp.const_mul c).cexp using 1 <;> ring

/-- Differentiate the finite characteristic expectation over a fixed law.
The weight on each graph is independent of height. -/
theorem finite_phase_deriv {ι : Type*} (S : Finset ι) (weight : ι → ℂ)
    (f : ι → ℝ → ℝ) (fprime : ι → ℝ) (eta : ℝ) (c : ℂ)
    (h : ∀ i ∈ S, HasDerivAt (f i) (fprime i) eta) :
    HasDerivAt (fun y => ∑ i ∈ S, weight i*Complex.exp (c*(f i y:ℂ)))
      (c*∑ i ∈ S, weight i*(fprime i:ℂ)*Complex.exp (c*(f i eta:ℂ))) eta := by
  have H : HasDerivAt (fun y => ∑ i ∈ S, weight i*Complex.exp (c*(f i y:ℂ)))
      (∑ i ∈ S, weight i*(c*(fprime i:ℂ)*Complex.exp (c*(f i eta:ℂ)))) eta :=
    HasDerivAt.sum (fun i hi => (phase_deriv (f i) (fprime i) eta c (h i hi)).const_mul (weight i))
  convert H using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms logTerm_deriv
#print axioms sum_log_resolvent_deriv
#print axioms phase_deriv
#print axioms finite_phase_deriv

end Vu.DefectSpectralLogDeriv
