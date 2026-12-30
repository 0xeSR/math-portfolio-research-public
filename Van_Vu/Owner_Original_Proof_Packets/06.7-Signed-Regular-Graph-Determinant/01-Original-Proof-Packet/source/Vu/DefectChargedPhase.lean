import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Actual smooth determinant phase and exterior phase factorization.
These deterministic/measure-theoretic ingredients implement the lift of
stationary rotation to sign-sensitive phase. The microscopic distribution
and graph coupling hypotheses remain separate. -/
noncomputable section
open Matrix MeasureTheory
namespace Vu.DefectChargedPhase

def unitPhase (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

theorem unitPhase_mul (z w : ℂ) :
    unitPhase (z*w)=unitPhase z*unitPhase w := by
  unfold unitPhase
  simp only [norm_mul,_root_.mul_inv_rev,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem unitPhase_norm {z : ℂ} (hz : z≠0) : ‖unitPhase z‖=1 := by
  unfold unitPhase
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- At fixed nonreal height the graph Schur determinant identity gives
the same charged exterior phase before and after a switch. -/
theorem exterior_phase_invariant (a m a' m' ext : ℂ)
    (h : a*m=ext) (h' : a'*m'=ext) :
    unitPhase a*unitPhase m=unitPhase a'*unitPhase m' := by
  rw [←unitPhase_mul,←unitPhase_mul,h,h']

theorem phase_orthogonal_conjugation {n : Type*} [Fintype n] [DecidableEq n]
    (O M : Matrix n n ℂ) (hO : O.transpose*O=1) :
    unitPhase (Matrix.det (O*M*O.transpose))=unitPhase (Matrix.det M) := by
  have ho : Matrix.det O*Matrix.det O=1 := by
    have h := congrArg Matrix.det hO
    simpa [Matrix.det_mul,Matrix.det_transpose] using h
  have hm : Matrix.det (O*M*O.transpose)=Matrix.det M := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    calc
      _ = (Matrix.det O*Matrix.det O)*Matrix.det M := by ring
      _ = _ := by rw [ho,one_mul]
  rw [hm]

/-- Smooth complex phase derivative for a scalar multiplicative logarithmic
velocity. This does not differentiate the discontinuous real sign. -/
theorem unitPhase_hasDerivAt (f : ℝ→ℂ) (x : ℝ) (a : ℂ)
    (hf : HasDerivAt f (a*f x) x) (hnz : f x≠0) :
    HasDerivAt (fun t=>unitPhase (f t))
      (Complex.I*(a.im:ℂ)*unitPhase (f x)) x := by
  have hn : 0<‖f x‖ := norm_pos_iff.mpr hnz
  have hre : HasDerivAt (fun t=>(f t).re) (a*f x).re x := by
    simpa only [Complex.reCLM_apply,Function.comp_apply] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have him : HasDerivAt (fun t=>(f t).im) (a*f x).im x := by
    simpa only [Complex.imCLM_apply,Function.comp_apply] using
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have hsq : HasDerivAt (fun t=>‖f t‖^2) (2*a.re*‖f x‖^2) x := by
    convert (hre.pow 2).add (him.pow 2) using 1
    · funext t
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring
    · rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      norm_num
      ring
  have hnorm : HasDerivAt (fun t=>‖f t‖) (a.re*‖f x‖) x := by
    have hh := hsq.sqrt (pow_ne_zero _ hn.ne')
    convert hh using 1
    · funext t
      rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    · rw [Real.sqrt_sq_eq_abs,abs_of_pos hn]
      field_simp [hn.ne']; ring
  have hd := (hnorm.inv hn.ne').smul hf
  convert hd using 1
  unfold unitPhase
  simp only [Complex.real_smul]
  push_cast
  have ha : a-(a.re:ℂ)=Complex.I*(a.im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [←ha]
  field_simp [Complex.ofReal_ne_zero.mpr hn.ne']; ring

/-- Conjugate a stationary rotation by an invariant involution in the
enlarged state space. In the application that state includes exterior
phase and the switch-stable magnitude mark. -/
theorem conjugated_marked_rotation {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (R C : S→S)
    (hR : MeasurePreserving R μ μ) (hC : MeasurePreserving C μ μ) :
    MeasurePreserving (C ∘ R ∘ C) μ μ :=
  hC.comp (hR.comp hC)

#print axioms unitPhase_mul
#print axioms unitPhase_norm
#print axioms exterior_phase_invariant
#print axioms phase_orthogonal_conjugation
#print axioms unitPhase_hasDerivAt
#print axioms conjugated_marked_rotation
end Vu.DefectChargedPhase
