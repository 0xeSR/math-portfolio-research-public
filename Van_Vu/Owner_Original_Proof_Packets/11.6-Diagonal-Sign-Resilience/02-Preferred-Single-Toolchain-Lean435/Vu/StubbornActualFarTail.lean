module

public import Vu.StubbornFarIntegral
public import Vu.StubbornFarFiniteTail
public import Vu.StubbornMomentMarkov

@[expose] public section

/-! Actual normalized high moment and Markov bound on the uniform
coefficient box, with finite TailConditions. The finite combinatorial
and countable measure layers are both used as verified theorems. -/
namespace Vu.StubbornActualFarTail

open MeasureTheory Finset
open scoped BigOperators ENNReal
open Vu.StubbornUniformBoxes Vu.StubbornFarIntegral Vu.StubbornClassAssembly
open Vu.StubbornGridMeasure Vu.StubbornShellSelection Vu.StubbornSelectedClassTail
open Vu.StubbornFarFiniteTail Vu.StubbornMomentMarkov
noncomputable section

variable {n k P M Cbits Kbits A T : ℕ}

def farValue (a b cutoff : ℝ) (z : Fin n → ℝ) : ℝ :=
  ‖∫ theta : ℝ, Vu.StubbornFarMoment.phaseWeight a b cutoff theta *
    ∏ i, (Real.cos (z i*theta):ℂ)‖

def boxMeasure (l u : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => uniformMeasure (l i) (u i))

theorem farValue_measurable (a b cutoff : ℝ) : Measurable (farValue (n:=n) a b cutoff) := by
  have hw : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      Vu.StubbornFarMoment.phaseWeight a b cutoff p.2) :=
    (Vu.StubbornFarMoment.phaseWeight_measurable a b cutoff).comp measurable_snd
  have hprod : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      ∏ i, (Real.cos (p.1 i*p.2):ℂ)) := by fun_prop
  exact (hw.mul hprod).stronglyMeasurable.integral_prod_right'.measurable.norm

theorem farValue_nonneg (a b cutoff : ℝ) (z : Fin n → ℝ) :
    0 ≤ farValue a b cutoff z := norm_nonneg _

theorem farValue_gaussian_bound (a b cutoff : ℝ) (hb : 0 < b) (z : Fin n → ℝ) :
    farValue a b cutoff z ≤ Real.sqrt (Real.pi/b) := by
  let f : ℝ → ℂ := fun theta => Vu.StubbornFarMoment.phaseWeight a b cutoff theta *
    ∏ i, (Real.cos (z i*theta):ℂ)
  have hm : Measurable f := by
    apply (Vu.StubbornFarMoment.phaseWeight_measurable a b cutoff).mul
    fun_prop
  have hiG : Integrable (fun theta : ℝ => Real.exp (-b*theta^2)) :=
    integrable_exp_neg_mul_sq hb
  have hdom (theta : ℝ) : ‖f theta‖ ≤ Real.exp (-b*theta^2) := by
    rw [show ‖f theta‖ = ‖Vu.StubbornFarMoment.phaseWeight a b cutoff theta‖ *
      ∏ i, |Real.cos (z i*theta)| by
      simp only [f,norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs]]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one _))).trans
      (phaseWeight_norm_le a b cutoff theta)
  have hi : Integrable f := hiG.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  calc
    _ ≤ ∫ theta, ‖f theta‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ theta : ℝ, Real.exp (-b*theta^2) := integral_mono hi.norm hiG hdom
    _ = _ := integral_gaussian b

theorem farValue_moment_integrable (a b cutoff : ℝ) (hb : 0 < b)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i < u i) (k : ℕ) :
    Integrable (fun z => (farValue a b cutoff z)^k) (boxMeasure l u) := by
  letI : ∀ i, IsProbabilityMeasure (uniformMeasure (l i) (u i)) :=
    fun i => ⟨uniformMeasure_univ _ _ (hlu i)⟩
  haveI : IsFiniteMeasure (boxMeasure l u) := by unfold boxMeasure; infer_instance
  have hm := (farValue_measurable (n:=n) a b cutoff).pow_const k
  apply (integrable_const ((Real.sqrt (Real.pi/b))^k : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (farValue_nonneg ..) _)]
  exact pow_le_pow_left₀ (farValue_nonneg ..) (farValue_gaussian_bound a b cutoff hb z) _

/-- Direct consequence of the normalized moment estimate, for the
actual uniform-box probability measure and actual far integral. -/
theorem far_event_of_normalized_moment (a b cutoff N s B : ℝ)
    (hb : 0 < b) (hN : 0 < N) (hs : 0 < s) (hB : 0 ≤ B)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i < u i) (k : ℕ)
    (hm : (N*s)^k*(∫ z, (farValue a b cutoff z)^k ∂boxMeasure l u) ≤ B) :
    boxMeasure l u {z | 1/(N*s) ≤ farValue a b cutoff z} ≤ ENNReal.ofReal B := by
  letI : ∀ i, IsProbabilityMeasure (uniformMeasure (l i) (u i)) :=
    fun i => ⟨uniformMeasure_univ _ _ (hlu i)⟩
  haveI : IsFiniteMeasure (boxMeasure l u) := by unfold boxMeasure; infer_instance
  have hMoment : (∫ z, (farValue a b cutoff z)^k ∂boxMeasure l u) ≤ (1/(N*s))^k*B := by
    rw [one_div_pow,one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hm)
  exact moment_markov (boxMeasure l u) (farValue a b cutoff) k (1/(N*s)) B
    (by positivity) hB (fun z => farValue_nonneg ..)
    (farValue_moment_integrable a b cutoff hb l u hlu k) hMoment

/-- With a verified finite parameter budget P≥M+2, the actual far
moment (and its probability of exceeding 1/(Ns)) is ≤2^(-Mn).
The Gaussian scale and constant factors are kept general here. -/
theorem actual_far_moment_of_params
    (params : TailConditions n k P Cbits Kbits A T)
    (hP : M+2 ≤ P) (hkEven : Even k)
    (hpoly : (4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1) ≤ 2^n)
    (a b cutoffA N c s G : ℝ) (hN : 0 < N) (hc : 0 < c) (hs : 0 < s)
    (hb : 2*s^2 ≤ b)
    (hscale : s/(N*(k:ℝ)) ≤ 1) (hsmax : s ≤ (k:ℝ))
    (hNmax : N/(2:ℝ)^n ≤ 1/(n:ℝ)^90) (hNmax' : N ≤ (2:ℝ)^n)
    (hCmax : Real.exp (b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4) ≤ (2:ℝ)^Cbits)
    (hG : 0 ≤ G) (hGmax : G ≤ (2:ℝ)^Cbits) (hKmax : kernelConstant c ≤ (2:ℝ)^Kbits)
    (hGaussian : Real.sqrt (Real.pi/b) ≤ G/s)
    (hFarCutoff : (2:ℝ)^T+1 ≤ cutoffA)
    (l u : Fin n → ℝ) (hL : ∀ i, c*N ≤ u i-l i) :
    (N*s)^k*(∫ z, (farValue a b (cutoffA/N) z)^k ∂boxMeasure l u) ≤ 1/(2:ℝ)^(M*n) ∧
      boxMeasure l u {z | 1/(N*s) ≤ farValue a b (cutoffA/N) z} ≤
        ENNReal.ofReal (1/(2:ℝ)^(M*n)) := by
  let C := Real.exp (b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4)
  let B : ℝ := 1/(2:ℝ)^(P*n)
  have hb' : 0 < b := (by positivity : 0 < 2*s^2).trans_le hb
  have hlu : ∀ i, l i < u i := fun i => sub_pos.mp ((mul_pos hc hN).trans_le (hL i))
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast params.hk
  have hh : 0 < 1/(N*(k:ℝ)) := by positivity
  have hMajor : ∀ t : Fin k → ℤ, ∀ theta : Fin k → ℝ,
      theta ∈ gridCell (1/(N*(k:ℝ))) t → (∀ j, cutoffA/N < |theta j|) →
      selectedShell params.hk t < 4*k →
      classMajorant n N s C (kernelConstant c) (gridClassLabel params.hk t) ≤ B := by
    intro t theta hcell hfar hsmall
    exact selected_classMajorant_tail params N s C c cutoffA hN hs (Real.exp_nonneg _) hc
      hNmax hsmax hCmax hKmax hFarCutoff t theta
      (mem_gridCell_abs_error (1/(N*(k:ℝ))) hh t theta hcell) hfar hsmall
  have hfarint := far_integral_bound params.hk a b (cutoffA/N) N c s B hN hc hs hb
    (by positivity) hscale l u hL hMajor
  have hm := uniform_box_far_moment l u hlu a b (cutoffA/N) hb' hkEven
  change (∫ z, (farValue a b (cutoffA/N) z)^k ∂boxMeasure l u) ≤
    ∫ theta : Fin k → ℝ, farIntegrand a b (cutoffA/N) l u theta at hm
  have hnorm := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (N*s)^k)).trans hfarint
  have hpolyR : (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ) ≤ (2:ℝ)^n :=
    by exact_mod_cast hpoly
  have hP' : n+(M+1)*n ≤ P*n := by nlinarith
  have hpowP := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hP'
  have hBsmall : (2:ℝ)^n*B ≤ 1/(2:ℝ)^((M+1)*n) := by
    dsimp [B]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,←pow_add]
    exact hpowP
  have hsmall : (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ)*B ≤
      1/(2:ℝ)^((M+1)*n) :=
    (mul_le_mul_of_nonneg_right hpolyR (by positivity)).trans hBsmall
  have hExtreme := extreme_shell_normalized_tail params N s G (kernelConstant c)
    hN hs hG (kernelConstant_nonneg c hc) hNmax' hGmax hKmax
  have hExtreme' : (N*s)^k*(Real.sqrt (Real.pi/b))^k*(kernelConstant c/(2:ℝ)^(2*k))^n ≤
      1/(2:ℝ)^(P*n) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hGaussian _) (by positivity))
      (pow_nonneg (div_nonneg (kernelConstant_nonneg c hc) (by positivity)) _)).trans hExtreme
  have hExtreme'' : (N*s)^k*(Real.sqrt (Real.pi/b))^k*(kernelConstant c/(2:ℝ)^(2*k))^n ≤
      1/(2:ℝ)^((M+1)*n) := hExtreme'.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega : M+1 ≤ P))))
  have hib : 2 ≤ (2:ℝ)^n := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1 ≤ n by exact params.hn)
    simpa using hp
  have hsum : 1/(2:ℝ)^((M+1)*n)+1/(2:ℝ)^((M+1)*n) ≤ 1/(2:ℝ)^(M*n) := by
    rw [show (M+1)*n=M*n+n by ring,pow_add]
    rw [← two_mul,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    calc
      _ ≤ (2:ℝ)^n*(2:ℝ)^(M*n) := mul_le_mul_of_nonneg_right hib (by positivity)
      _ = _ := by ring
  have hfinal := hnorm.trans ((add_le_add hsmall hExtreme'').trans hsum)
  exact ⟨hfinal,far_event_of_normalized_moment a b (cutoffA/N) N s _ hb' hN hs
    (by positivity) l u hlu k hfinal⟩

#print axioms farValue_measurable
#print axioms farValue_gaussian_bound
#print axioms farValue_moment_integrable
#print axioms far_event_of_normalized_moment
#print axioms actual_far_moment_of_params

end
end Vu.StubbornActualFarTail
