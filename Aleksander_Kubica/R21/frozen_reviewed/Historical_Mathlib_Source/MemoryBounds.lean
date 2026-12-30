import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
Checked parts of the optical and spin-memory arguments.
No assertion here identifies a physical device with the hypotheses.
-/
open Finset Real
set_option autoImplicit false
namespace MemoryBounds

section Reservoir
variable {ι : Type*} [Fintype ι]

/-- Finite two-measurement heat bound. Rows are initial bath labels.
The column mass bound is the memory dimension, including retained scratch. -/
theorem cold_tail (E : ι → ℝ) (P : ι → ι → ℝ) (β L D : ℝ)
    (hβ : 0 ≤ β) (hp : ∀ i j, 0 ≤ P i j)
    (hc : ∀ j, ∑ i, P i j ≤ D) :
    (∑ i, ∑ j, if E j + L ≤ E i then exp (-β * E i) * P i j else 0)
    ≤ (exp (-β * L) * D) * ∑ j, exp (-β * E j) := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  calc
    _ ≤ ∑ i, exp (-β * L) * exp (-β * E j) * P i j := by
      apply sum_le_sum
      intro i _
      split_ifs with h
      · apply mul_le_mul_of_nonneg_right _ (hp i j)
        rw [← exp_add, exp_le_exp]
        nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)]
      · exact mul_nonneg (by positivity) (hp i j)
    _ = exp (-β * L) * exp (-β * E j) * ∑ i, P i j := by rw [mul_sum]
    _ ≤ exp (-β * L) * exp (-β * E j) * D :=
      mul_le_mul_of_nonneg_left (hc j) (by positivity)
    _ = _ := by ring

/-- Gibbs domination for populations. No stationarity of the initial state. -/
theorem hot_tail (E p : ι → ℝ) (P : ι → ι → ℝ) (β f e : ℝ)
    (hβ : 0 ≤ β) (hp : ∀ i, p i ≤ exp (β*f) * exp (-β * E i))
    (hP : ∀ i j, 0 ≤ P i j)
    (hstationary : ∀ j, ∑ i, exp (-β * E i) * P i j = exp (-β * E j)) :
    (∑ j, if e ≤ E j then ∑ i, p i * P i j else 0)
    ≤ (Fintype.card ι : ℝ) * exp (-β*(e-f)) := by
  calc
    _ ≤ ∑ _j : ι, exp (-β*(e-f)) := by
      apply sum_le_sum
      intro j _
      split_ifs with h
      · calc
          _ ≤ ∑ i, (exp (β*f) * exp (-β*E i)) * P i j :=
            sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hp i) (hP i j))
          _ = exp (β*f) * exp (-β * E j) := by
            rw [← hstationary j, mul_sum]
            simp only [mul_assoc]
          _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith
      · positivity
    _ = _ := by simp
end Reservoir

section Collar
variable {A : Type*} [NormedRing A]

/-- A finite path starting in R 0 remains in C through step m.
The propagation identities express the bandwidth of a single step. -/
theorem confined_paths (K C : A) (R : ℕ → A) (m : ℕ)
    (inside : ∀ j ≤ m, R j * C = R j)
    (step : ∀ j < m, R j * K * R (j+1) = R j * K) :
    R 0 * K^m = R 0 * (C*K*C)^m := by
  have aux : ∀ j ≤ m, R 0 * K^j = R 0 * (C*K*C)^j ∧
      R 0 * K^j * R j = R 0 * K^j ∨ j = 0 := by
    intro j hj
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      have jlt : j < m := hj
      have prop : R 0 * K^j * K * R (j+1) = R 0 * K^j * K := by
        rcases ih (by omega) with ⟨-,prev⟩ | hj0
        · calc
            _ = R 0 * K^j * (R j * K * R (j+1)) := by
              rw [← mul_assoc, ← mul_assoc, prev]
            _ = _ := by rw [step j jlt, ← mul_assoc, prev]
        · subst j; simpa using step 0 jlt
      have cut : R 0 * K^j * C = R 0 * K^j := by
        rcases ih (by omega) with ⟨-,prev⟩ | hj0
        · calc
            _ = R 0 * K^j * (R j * C) := by rw [← mul_assoc, prev]
            _ = _ := by rw [inside j (by omega), prev]
        · subst j; simpa using inside 0 (by omega)
      have prev_eq : R 0 * K^j = R 0 * (C*K*C)^j := by
        rcases ih (by omega) with ⟨q,-⟩ | hj0
        · exact q
        · simp [hj0]
      left
      constructor
      · rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← prev_eq,
            ← mul_assoc, ← mul_assoc, cut]
        calc
          _ = R 0 * K^j * K * (R (j+1)*C) := by rw [inside (j+1) hj, prop]
          _ = _ := by rw [← mul_assoc, prop]
      · simpa only [pow_succ, ← mul_assoc] using prop
  rcases aux m le_rfl with ⟨q,-⟩ | hm
  · exact q
  · simp [hm]

/-- Low-energy projector compression using a power filter.
K is hI-H/n. L is its restricted inverse on F. -/
theorem barrier [NormOneClass A] (K C F L : A) (R : ℕ → A) (m : ℕ) (a b : ℝ)
    (inside : ∀ j ≤ m, R j * C = R j)
    (step : ∀ j < m, R j * K * R (j+1) = R j * K)
    (hR : ‖R 0‖ ≤ 1) (hF : ‖F‖ ≤ 1) (hinv : K * F * L = F)
    (hK : ‖C*K*C‖ ≤ a) (hL : ‖L‖ ≤ b) :
    ‖R 0 * F‖ ≤ (a*b)^m := by
  have powers : ∀ i : ℕ, K^i * F * L^i = F := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ', mul_assoc (K^i) K F, ← mul_assoc, mul_assoc (K^i), hinv, ih]
  have eq : R 0 * F = (R 0 * (C*K*C)^m) * (F * L^m) := by
    rw [← confined_paths K C R m inside step, mul_assoc, ← mul_assoc (K^m), powers m]
  have ha := (norm_nonneg _).trans hK
  have hb := (norm_nonneg _).trans hL
  rw [eq, mul_pow]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul _ _ (norm_nonneg _) (pow_nonneg ha _)
  · exact (norm_mul_le _ _).trans ((mul_le_mul hR
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hK m))
      (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  · exact (norm_mul_le _ _).trans ((mul_le_mul hF
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hL m))
      (norm_nonneg _) zero_le_one).trans (one_mul _).le)
end Collar

/-- Entropy enclosure, with the zero eigenvalue included. -/
theorem entropy_scalar (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ x * Real.log x - x * Real.log t - x + t ∧
    x * Real.log x - x * Real.log t - x + t ≤ (x-t)^2 / t := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp; field_simp; constructor <;> nlinarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ht h)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos h ht)
  rw [Real.log_div ht.ne' h.ne'] at h₁
  rw [Real.log_div h.ne' ht.ne'] at h₂
  have z := (le_div_iff₀ h).mp (show Real.log t - Real.log x + 1 ≤ t/x by linarith)
  constructor
  · nlinarith
  · rw [le_div_iff₀ ht]
    have y := (le_div_iff₀ ht).mp (show Real.log x - Real.log t + 1 ≤ x/t by linarith)
    nlinarith [mul_le_mul_of_nonneg_left y h.le]

/-- Soft-decision inequality on a wrong inner decision. -/
theorem wrong_charge (d r z : ℝ) (hd : 0 < d) (ht : d ≤ r+z) :
    2 - 4*r^2/d^2 ≤ 4*z^2/d^2 := by
  field_simp
  nlinarith [sq_nonneg (r-z), sq_nonneg (z+r-d)]

section LocalFaults
/-- The positive diagonal test has weights zero and one at the end. -/
theorem tilt_endpoint (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (h : s^2 + c^2 = 1) :
    s^2 - s*c*(s/c) = 0 ∧ s^2 + s*c*(c/s) = 1 := by
  constructor
  · field_simp; ring
  · field_simp
    nlinarith [congrArg (fun x : ℝ => s*x) h]

theorem tilt_gap (s c d : ℝ) (hs : 0 < s) (hc : 0 < c)
    (h : s^2 + c^2 = 1) :
    d * (c/s + s/c) = d/(s*c) := by
  field_simp
  nlinarith [congrArg (fun x : ℝ => d*x) h]

theorem tilt_slopes (x : ℝ) (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    HasDerivAt (Real.sin / Real.cos) (1 / Real.cos x ^ 2) x ∧
    HasDerivAt (Real.cos / Real.sin) (-1 / Real.sin x ^ 2) x := by
  constructor
  · have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hc
    have hEq : (Real.cos x * Real.cos x - Real.sin x * (-Real.sin x)) / Real.cos x ^ 2 =
        1 / Real.cos x ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq x]
    simpa only [hEq] using h
  · have h := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
    have hEq : ((-Real.sin x) * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 =
        -1 / Real.sin x ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq x]
    simpa only [hEq] using h

/-- Algebraic derivative estimate after operator Cauchy--Schwarz. -/
theorem tilt_sign (s c a b w : ℝ) (hs : 0 < s) (hc : 0 < c)
    (hw : w ≤ a*b) :
    -a^2 / c^2 - b^2 / s^2 + 2*w/(s*c) ≤ 0 := by
  field_simp
  nlinarith [sq_nonneg (a*s-b*c),mul_le_mul_of_nonneg_right hw (mul_pos hs hc).le]

/-- Integrate a finite tensor test when its derivative satisfies the local
    estimates. This theorem does not assume probabilistic independence. -/
theorem tilted_path {ι : Type*} [Fintype ι] (T : ℝ) (ht : 0 ≤ T)
    (F : ℝ → ℝ) (p : ι → ℝ)
    (hf : ContinuousOn F (Set.Icc 0 T))
    (hd : DifferentiableOn ℝ F (interior (Set.Icc 0 T)))
    (h0 : F 0 ≤ ∏ i, p i)
    (hlocal : ∀ x ∈ interior (Set.Icc 0 T), ∃ s c a b w d : ι → ℝ,
      (∀ i, 0 < s i ∧ 0 < c i ∧ 0 ≤ d i ∧ w i ≤ a i*b i) ∧
      deriv F x ≤ ∑ i, d i * (-(a i)^2 / (c i)^2 - (b i)^2 / (s i)^2 +
        2*w i/(s i*c i))) :
    F T ≤ ∏ i, p i := by
  have hn : ∀ x ∈ interior (Set.Icc 0 T), deriv F x ≤ 0 := by
    intro x hx
    obtain ⟨s,c,a,b,w,d,H,J⟩ := hlocal x hx
    apply J.trans
    apply sum_nonpos
    intro i _
    obtain ⟨hs,hc,hd',hw⟩ := H i
    exact mul_nonpos_of_nonneg_of_nonpos hd' (tilt_sign _ _ _ _ _ hs hc hw)
  have h := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hf hd hn
  exact (h (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht).trans h0

/-- The 127-pair CSS example. The probability argument supplies the first inequality. -/
theorem batch_budget (e : ℝ)
    (he : e ≤ (Nat.choose 127 8 : ℝ) * (Real.sin (1/50))^16) :
    e < 9 / 10^16 := by
  have ha : 0 ≤ Real.sin (1/50) := by
    have h := Real.sin_gt_sub_cube (x := 1/50) (by norm_num)
    norm_num at h
    linarith
  have hb := Real.sin_le (x := 1/50) (by norm_num)
  have hchoose : Nat.choose 127 8 = 1340346236625 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [hchoose] at he
  apply lt_of_le_of_lt (he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha hb 16) (by positivity)))
  norm_num

end LocalFaults


section ExchangeChain
/-- A matching on the open path, with endpoints idling when unpaired. -/
def route (parity : Bool) (k : ℕ) : ℕ :=
  if k % 2 = parity.toNat then (if k < 5 then k+1 else k) else k-1

def position (p : Bool) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | t+1 => route (if t % 2 = 0 then p else !p) (position p i t)

def visits (p : Bool) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => visits p i j t + if position p i t = j then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem six_site_cycle : ∀ (p : Bool) (i j : Fin 6),
    position p i 12 = i.val ∧ visits p i j 12 = 2 := by
  decide +kernel

/-- A self-refocusing two-site exchange leaves an integrated contribution
    equal to the mean of its incoming and outgoing label contributions. -/
theorem mean_cycle (x : ℕ → ℝ) (h : x 12 = x 0) :
    ∑ k ∈ range 12, (x k + x (k+1))/2 = ∑ k ∈ range 12, x k := by
  rw [← sum_div, sum_add_distrib]
  have q := sum_range_succ' x 12
  rw [sum_range_succ, h] at q
  linarith

theorem echo_weights (a b c L U : ℝ) :
    L*(a+b+c) + (L+U/2)*(-a-b-c) + (U/2)*(a-b-c) + U*(b+c) = 0 := by
  ring

end ExchangeChain

end MemoryBounds
#print axioms MemoryBounds.barrier
#print axioms MemoryBounds.cold_tail
#print axioms MemoryBounds.hot_tail
#print axioms MemoryBounds.entropy_scalar
#print axioms MemoryBounds.wrong_charge

#print axioms MemoryBounds.tilted_path
#print axioms MemoryBounds.batch_budget

#print axioms MemoryBounds.tilt_endpoint
#print axioms MemoryBounds.tilt_gap
#print axioms MemoryBounds.tilt_slopes
#print axioms MemoryBounds.tilt_sign
#print axioms MemoryBounds.confined_paths
#print axioms MemoryBounds.six_site_cycle
#print axioms MemoryBounds.mean_cycle
#print axioms MemoryBounds.echo_weights

