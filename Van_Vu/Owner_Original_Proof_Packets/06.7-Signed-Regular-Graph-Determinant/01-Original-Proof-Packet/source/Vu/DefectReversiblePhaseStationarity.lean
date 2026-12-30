import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-!
Kernel replay: clean Lean 4.19 exit0; five printed standard-axiom endpoints.

# Exact finite uniform reversible characteristic stationarity

Actual finite uniform involutive-switch expectation, global quadratic
and cubic complex unit-phase remainders, and the exact first/second
weighted stationarity equations with bounded expected remainder.
This does not assume independence after an accepted/rejected switch.
-/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectReversiblePhaseStationarity

def phase (c x : ℝ) : ℂ := Complex.exp (((c*x:ℝ):ℂ)*Complex.I)

theorem phase_norm (c x : ℝ) : ‖phase c x‖=1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem phase_add (c x y : ℝ) : phase c (x+y)=phase c x*phase c y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem global_phase_quadratic (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I‖≤3*|x|^2 := by
  let z : ℂ := (x:ℂ)*Complex.I
  change ‖Complex.exp z-1-z‖≤3*|x|^2
  have hn : ‖z‖=|x| := by simp [z,norm_mul,Real.norm_eq_abs]
  by_cases hsmall : ‖z‖≤1
  · have H := Complex.norm_exp_sub_one_sub_id_le hsmall
    rw [hn] at H
    nlinarith [sq_nonneg |x|]
  · have hbig : 1≤|x| := by rw [hn] at hsmall; linarith
    have hphase : ‖Complex.exp z‖=1 := by
      rw [Complex.norm_exp]
      simp [z,Complex.mul_re]
    have HH : ‖Complex.exp z-1-z‖≤2+|x| := by
      calc
        _ ≤ ‖Complex.exp z-1‖+‖z‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp z‖+‖(1:ℂ)‖+‖z‖ :=
          add_le_add_right (norm_sub_le _ _) _
        _ = _ := by rw [hphase,hn];norm_num
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hbig)]

theorem global_phase_cubic (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I-
      (((x:ℂ)*Complex.I)^2)/2‖≤4*|x|^3 := by
  let z : ℂ := (x:ℂ)*Complex.I
  change ‖Complex.exp z-1-z-z^2/2‖≤4*|x|^3
  have hn : ‖z‖=|x| := by simp [z,norm_mul,Real.norm_eq_abs]
  by_cases hsmall : ‖z‖≤1
  · have H := Complex.exp_bound hsmall (n:=3) (by norm_num)
    have Hsum : (∑ m ∈ Finset.range 3, z^m/(m.factorial:ℂ))=1+z+z^2/2 := by
      norm_num [Finset.sum_range_succ]
    rw [Hsum] at H
    have Heq : Complex.exp z-(1+z+z^2/2)=Complex.exp z-1-z-z^2/2 := by ring
    rw [Heq,hn] at H
    norm_num at H
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have hbig : 1≤|x| := by rw [hn] at hsmall;linarith
    have hphase : ‖Complex.exp z‖=1 := by
      rw [Complex.norm_exp]
      simp [z,Complex.mul_re]
    have H : ‖Complex.exp z-1-z-z^2/2‖≤2+|x|+|x|^2/2 := by
      calc
        _ ≤ ‖Complex.exp z-1-z‖+‖z^2/2‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp z-1‖+‖z‖+‖z^2/2‖ :=
          add_le_add_right (norm_sub_le _ _) _
        _ ≤ ‖Complex.exp z‖+‖(1:ℂ)‖+‖z‖+‖z^2/2‖ :=
          add_le_add_right (add_le_add_right (norm_sub_le _ _) _) _
        _ = _ := by rw [hphase,hn,norm_div,norm_pow,hn];norm_num
    have hx2 : |x|≤|x|^2 := by
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hbig)]
    have hx3 : |x|^2≤|x|^3 := by
      nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr hbig)]
    linarith

def increment {Ω : Type*} (τ : Ω≃Ω) (X : Ω→ℝ) (w : Ω) : ℝ :=
  X (τ w)-X w

/-- Uniform reversible proposal law, exact phase increment stationarity.
The reversal equiv may fix rejected proposals. -/
theorem finite_phase_stationarity {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) :
    (𝔼 w, phase c (X w)*(phase c (increment τ X w)-1))=0 := by
  calc
    _ = 𝔼 w, (phase c (X (τ w))-phase c (X w)) := by
      apply Finset.expect_congr rfl
      intro w _
      rw [mul_sub,mul_one,←phase_add]
      unfold increment
      rw [show X w+(X (τ w)-X w)=X (τ w) by ring]
    _ = _ := by
      rw [Finset.expect_sub_distrib]
      have H := Fintype.expect_equiv τ
        (fun w => phase c (X (τ w))) (fun w => phase c (X w)) (by intro;rfl)
      rw [H,sub_self]

def phaseRemainder (c x : ℝ) : ℂ :=
  phase c x-1-(((c:ℂ)*Complex.I)*(x:ℂ))-
    ((c:ℂ)*Complex.I)^2*(x:ℂ)^2/2

theorem phaseRemainder_bound (c x : ℝ) :
    ‖phaseRemainder c x‖≤4*|c|^3*|x|^3 := by
  unfold phaseRemainder phase
  have h1 : (c:ℂ)*Complex.I*(x:ℂ)=((c*x:ℝ):ℂ)*Complex.I := by push_cast;ring
  have h2 : ((c:ℂ)*Complex.I)^2*(x:ℂ)^2=(((c*x:ℝ):ℂ)*Complex.I)^2 := by push_cast;ring
  rw [h1,h2]
  calc
    _ ≤ 4*(|c| * |x|)^3 := by simpa only [abs_mul] using global_phase_cubic (c*x)
    _ = _ := by rw [mul_pow]; ring

def weightedLinear {Ω : Type*} [Fintype Ω] (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) : ℂ :=
  𝔼 w, phase c (X w)*(increment τ X w:ℂ)

def weightedQuadratic {Ω : Type*} [Fintype Ω] (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) : ℂ :=
  𝔼 w, phase c (X w)*(increment τ X w:ℂ)^2

def weightedRemainder {Ω : Type*} [Fintype Ω] (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) : ℂ :=
  𝔼 w, phase c (X w)*phaseRemainder c (increment τ X w)

/-- Exact stationary Taylor equation, before any asymptotic drift/variance
approximations. The sign of the quadratic coefficient is exact. -/
theorem finite_weighted_stationarity {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) :
    0=((c:ℂ)*Complex.I)*weightedLinear τ X c-
      ((c:ℂ)^2/2)*weightedQuadratic τ X c+weightedRemainder τ X c := by
  rw [← finite_phase_stationarity τ X c]
  unfold weightedLinear weightedQuadratic weightedRemainder
  simp only [Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_add_distrib]
  -- Explicitly combine the three finite expectations by linearity.
  rw [← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro w _
  unfold phaseRemainder
  ring_nf
  simp [Complex.I_sq]

/-- Expected cubic remainder is controlled by the actual third absolute
switch-increment moment; no maximum logdet or bad-event moment is hidden. -/
theorem weightedRemainder_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) :
    ‖weightedRemainder τ X c‖≤(4*|c|^3)*(𝔼 w, |increment τ X w|^3) := by
  unfold weightedRemainder
  calc
    _ ≤ 𝔼 w, ‖phase c (X w)*phaseRemainder c (increment τ X w)‖ :=
      RCLike.norm_expect_le (K:=ℂ)
    _ ≤ 𝔼 w, (4*|c|^3)*|increment τ X w|^3 := by
      apply Finset.expect_le_expect
      intro w _
      rw [norm_mul,phase_norm,one_mul]
      exact phaseRemainder_bound c _
    _ = _ := (Finset.mul_expect _ _ _).symm

#print axioms global_phase_quadratic
#print axioms global_phase_cubic
#print axioms finite_phase_stationarity
#print axioms finite_weighted_stationarity
#print axioms weightedRemainder_bound

end Vu.DefectReversiblePhaseStationarity
