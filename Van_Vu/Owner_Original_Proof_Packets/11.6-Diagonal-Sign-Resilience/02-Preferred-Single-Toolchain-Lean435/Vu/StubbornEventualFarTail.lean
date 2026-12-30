module

public import Vu.StubbornActualFarTail
public import Vu.StubbornMomentParameters
public import Vu.StubbornFarScale

@[expose] public section

/-! Eventual uniform far-frequency moment and event estimate with actual
Gaussian scale b=n/2, s=√n/2. Constants and the even moment size are
chosen independently of the coefficient box, center and scale N. -/
namespace Vu.StubbornEventualFarTail

open MeasureTheory
open scoped BigOperators ENNReal
open Vu.StubbornActualFarTail Vu.StubbornMomentParameters
open Vu.StubbornFarFiniteTail Vu.StubbornShellSelection Vu.StubbornSelectedClassTail
open Vu.StubbornFarScale
noncomputable section

/-- For every desired positive binary exponential exponent M and fixed
box-length/lower-scale constants c,cstar, all sufficiently large n have
an even moment size k giving the actual signed far-frequency bound and
its Markov event bound, uniformly in every eligible coefficient box. -/
theorem eventual_uniform_far_tail (M : ℕ) (c cstar : ℝ) (hc : 0 < c) (hcstar : 0 < cstar) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ, 0 < k ∧ Even k ∧
      ∀ (N a : ℝ) (l u : Fin n → ℝ),
        cstar*Real.sqrt (n:ℝ) ≤ N →
        N/(2:ℝ)^n ≤ 1/(n:ℝ)^90 →
        (∀ i, c*N ≤ u i-l i) →
        (N*(Real.sqrt (n:ℝ)/2))^k*
          (∫ z, (farValue a ((n:ℝ)/2) ((n:ℝ)^3/N) z)^k ∂boxMeasure l u) ≤
            1/(2:ℝ)^(M*n) ∧
        boxMeasure l u {z | 1/(N*(Real.sqrt (n:ℝ)/2)) ≤
          farValue a ((n:ℝ)/2) ((n:ℝ)^3/N) z} ≤ ENNReal.ofReal (1/(2:ℝ)^(M*n)) := by
  obtain ⟨Cbits,hCbits⟩ := pow_unbounded_of_one_lt
    (max (2:ℝ) (Real.exp (1/(8*cstar^2)))) (by norm_num : (1:ℝ)<2)
  have hCmax : Real.exp (1/(8*cstar^2)) ≤ (2:ℝ)^Cbits :=
    (le_max_right ..).trans hCbits.le
  have hGmax : (2:ℝ) ≤ (2:ℝ)^Cbits := (le_max_left ..).trans hCbits.le
  obtain ⟨Kbits,hKbits⟩ := pow_unbounded_of_one_lt (kernelConstant c)
    (by norm_num : (1:ℝ)<2)
  obtain ⟨extra,hExtra⟩ := exists_nat_gt (1/(2*cstar))
  let P := M+2+extra
  let a₀ := momentMultiplier P Cbits Kbits
  let T := lossThreshold P Cbits Kbits
  refine ⟨2^(logThreshold a₀ T), ?_⟩
  intro n hnlarge
  let k := momentDimension a₀ n
  obtain ⟨params,hEven,hksq,hcut,hpoly⟩ := eventual_tail_conditions P Cbits Kbits n hnlarge
  change TailConditions n k P Cbits Kbits (largeBudget a₀) T at params
  refine ⟨k,params.hk,hEven,?_⟩
  intro N a l u hNlo hNmax hL
  let h := Real.sqrt (n:ℝ)
  let s := h/2
  let b := (n:ℝ)/2
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast params.hn
  have hh : 0 < h := Real.sqrt_pos.mpr hnR
  have hh2 : h^2 = (n:ℝ) := Real.sq_sqrt hnR.le
  have hN : 0 < N := (mul_pos hcstar hh).trans_le hNlo
  have hs : 0 < s := by dsimp [s]; positivity
  have hkextra : 1/(2*cstar) ≤ (k:ℝ) := by
    have hkBig := tail_dimension_large_enough params
    apply hExtra.le.trans
    exact_mod_cast (show extra ≤ k by dsimp [P] at hkBig; omega)
  obtain ⟨hC,hGauss,hNmax',hscale,hsratio⟩ :=
    far_scale_constants n k h cstar N params.hn params.hk hh hh2 hcstar hN hNlo hNmax hksq hkextra
  have hsmax : s ≤ (k:ℝ) := (div_le_one (by exact_mod_cast params.hk : (0:ℝ)<(k:ℝ))).mp hsratio
  have hb : 2*s^2 ≤ b := by
    dsimp [s,b]
    nlinarith [hh2]
  have hFarCutoff : (2:ℝ)^T+1 ≤ (n:ℝ)^3 := by exact_mod_cast hcut
  have hC' : Real.exp (b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4) ≤ Real.exp (1/(8*cstar^2)) := by
    rw [show b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4 = ((n:ℝ)/2)*(k:ℝ)/(N*(k:ℝ))^2/4 by
      dsimp [b]; rw [one_div_pow]; ring]
    exact hC
  exact actual_far_moment_of_params params (by dsimp [P]; omega) hEven hpoly
    a b ((n:ℝ)^3) N c s 2 hN hc hs hb hscale hsmax hNmax hNmax'
    (hC'.trans hCmax) (by norm_num) hGmax hKbits.le hGauss hFarCutoff l u hL

#print axioms eventual_uniform_far_tail

end
end Vu.StubbornEventualFarTail
