import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Finite algebra for the four-defect logdet switching argument

These statements check exact finite sum/matrix contractions and scalar
coefficients in the proposed transport proof. They do not assert asymptotic
covariance, a probability coupling, local law, or a determinant CLT.
-/

open scoped BigOperators
namespace Vu.DefectSwitchingAlgebra


/-- The four-index summation giving cross-block resolvent covariance.
The transposes are explicit, so no symmetry or commutation assumption is
silently used. Specializing to symmetric adjacency transition matrices and
resolvents gives the trace formula in the transport proof. -/
theorem crossMoment_eq_trace {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (T U G H : Matrix ι ι R) :
    (∑ i', ∑ j', ∑ j, ∑ i, T i i' * U j j' * G i j * H i' j') =
      Matrix.trace (T.transpose * G * U * H.transpose) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i' _
  change _ = (T.transpose * G * U * H.transpose) i' i'
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j' _
  change _ = (T.transpose * G * U) i' j' * H.transpose j' i'
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (T.transpose * G) i' j * U j j' * H.transpose j' i'
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_apply]
  ring

/-- The scalar determinant of the rank-two switch using its two quadratic
forms and mixed form. This expands the polynomial exactly. -/
def switchPolynomial (Z X Y : ℂ) : ℂ := (1 - Z)^2 - X*Y

/-- The trace-drift polynomial at common diagonal mean m and directed-edge
mean g. -/
def tracePolynomial (g m : ℂ) : ℂ := (1 - 2*g)^2 - 4*m^2

/-- Algebra of the exact conditional drift. Here p2 and uv are the
same-edge second moments, T0 and T2 are the two trace contractions, R0
is the cross-edge first moment, and Q is the expected cavity/deletion
ratio product. The moment identities themselves are supplied separately. -/
theorem switch_mean_reconstruction (g m R0 T0 T2 p2 uv Q : ℂ)
    (h : p2 - uv = g - Q) :
    (1 - 2*(2*g-2*R0) +
        (2*p2 + 2*g^2 - 8*g*R0 + 2*T0 + 2*T2) -
        (2*uv+2*m^2-8*m*R0+4*T2)) - 1 =
      (tracePolynomial g m - 1)/2 - 2*Q +
        4*R0 + 8*R0*(m-g) + 2*(T0-T2) := by
  unfold tracePolynomial
  linear_combination 2*h

/-- Cavity offdiagonal numerator identity from the edge block after deletion. -/
theorem cavity_numerator (p u v : ℂ) :
    p^2 - u*v = p - ((1-p)*p + u*v) := by
  ring

/-- D_trace at the regular-graph trace relation g=(1+zm)/d. -/
noncomputable def Dtrace (z d m : ℂ) : ℂ :=
  tracePolynomial ((1+z*m)/d) m

/-- Exact quadratic expansion (not a stochastic Taylor estimate). -/
theorem Dtrace_expand (z d m e : ℂ) :
    Dtrace z d (m+e) = Dtrace z d m +
      (-4*(z/d)*(1-2/d-2*z*m/d)-8*m)*e +
      (4*(z/d)^2-4)*e^2 := by
  unfold Dtrace tracePolynomial
  ring

/-- The tree mean makes the determinant ratio one, by the Kesten quadratic. -/
theorem Dtrace_eq_one_of_kesten (z d m : ℂ) (hd : d ≠ 0)
    (h : (z^2-d^2)*m^2-(d-2)*z*m-(d-1)=0) :
    Dtrace z d m = 1 := by
  unfold Dtrace tracePolynomial
  field_simp [hd]
  linear_combination 4*h

/-- Four distinct real defect-entry terms of variance V_b/2 yield the
coefficient 8*y in the switch variance (y=πρ_d(0)). -/
theorem defect_variance_coefficient (q y : ℝ) (hq : q ≠ 0)
    (hq1 : q+1 ≠ 0) :
    4 * (2*q/(q+1))^2 * (((q+1)/q)^2*y) / 2 = 8*y := by
  field_simp [hq,hq1]
  ring

/-- The signed alternate-phase cavity correction coefficient. -/
theorem alternate_phase_coefficient (q y : ℝ) (hq : q ≠ 0)
    (hq1 : q+1 ≠ 0) :
    (q/(q+1)) * (2*q/(q+1)) * (((q+1)/q)^2*y) / 2 = y := by
  field_simp [hq,hq1]
  ring

#print axioms crossMoment_eq_trace
#print axioms switch_mean_reconstruction
#print axioms cavity_numerator
#print axioms Dtrace_expand
#print axioms Dtrace_eq_one_of_kesten
#print axioms defect_variance_coefficient
#print axioms alternate_phase_coefficient

end Vu.DefectSwitchingAlgebra
