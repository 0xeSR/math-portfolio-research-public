module

public import Vu.StubbornSelectedClassTail

@[expose] public section

/-! Uniform finite small-shell tail plus elementary extreme-shell
normalization. The only remaining step from here to the moment
integral is measurable/countable cell integration. -/
namespace Vu.StubbornFarFiniteTail

open Finset
open scoped BigOperators
open Vu.StubbornClassAssembly
open Vu.StubbornSelectedClassTail
open Vu.StubbornShellSelection
noncomputable section

variable {k n M Cbits Kbits A T : ℕ}

/-- Every finite collection of nonextreme far grid cells has normalized
moment mass at most 2^(-Mn). The local cell integral majorant is the
only analytic input to this finite sum theorem. -/
theorem finite_far_small_shell_tail
    (params : TailConditions n k (M+1) Cbits Kbits A T)
    (hpoly : (4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1) ≤ 2^n)
    (N s C c cutoffA : ℝ) (hN : 0 < N) (hs : 0 < s) (hC : 0 ≤ C) (hc : 0 < c)
    (hNmax : N/(2:ℝ)^n ≤ 1/(n:ℝ)^90) (hsmax : s ≤ (k:ℝ))
    (hCmax : C ≤ (2:ℝ)^Cbits) (hKmax : kernelConstant c ≤ (2:ℝ)^Kbits)
    (hFarCutoff : (2:ℝ)^T+1 ≤ cutoffA) (hscale : s/(N*(k:ℝ)) ≤ 1)
    (S : Finset (Fin k → ℤ)) (hsmall : ∀ t ∈ S, selectedShell params.hk t < 4*k)
    (hFarCell : ∀ t ∈ S, ∃ theta : Fin k → ℝ,
      (∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2) ∧
      (∀ i, cutoffA/N < |theta i|))
    (mass : (Fin k → ℤ) → ℝ)
    (hmass : ∀ t ∈ S, mass t ≤
      C*(1/(N*(k:ℝ)))^k*(gridKernelFactor params.hk c t)^n*
        (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs)) :
    (N*s)^k*(∑ t ∈ S, mass t) ≤ 1/(2:ℝ)^(M*n) := by
  let B : ℝ := 1/(2:ℝ)^((M+1)*n)
  have hMajor : ∀ t ∈ S, classMajorant n N s C (kernelConstant c)
      (gridClassLabel params.hk t) ≤ B := by
    intro t ht
    obtain ⟨theta,hcell,hfar⟩ := hFarCell t ht
    exact selected_classMajorant_tail params N s C c cutoffA hN hs hC hc hNmax hsmax
      hCmax hKmax hFarCutoff t theta hcell hfar (hsmall t ht)
  have hh := small_shell_finite_sum params.hk S hsmall n N s C c B hN hs hC hc
    (by positivity) hscale mass hmass hMajor
  have hp : (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast hpoly
  calc
    _ ≤ (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ)*B := hh
    _ ≤ (2:ℝ)^n*B := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by
      dsimp [B]
      rw [Nat.add_mul,pow_add]
      field_simp
      ring

/-- The chosen moment dimension dominates the bits spent on all
constant factors in the extreme-shell Gaussian contribution. -/
theorem tail_dimension_large_enough (params : TailConditions n k M Cbits Kbits A T) :
    M+Cbits+Kbits ≤ k := by
  have h1 := params.largeThreshold
  unfold tailPenalty at h1
  have h2 := params.length
  omega

/-- Extreme-shell normalization: if the Gaussian integral is at most
(G/s)^k, then the extreme kernel bound (K/2^(2k))^n yields 2^(-Mn)
after scaling by (Ns)^k. The Gaussian constant and kernel constant
cost only their explicit binary bits. -/
theorem extreme_shell_normalized_tail (params : TailConditions n k M Cbits Kbits A T)
    (N s G K : ℝ) (hN : 0 < N) (hs : 0 < s) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hNmax : N ≤ (2:ℝ)^n) (hGmax : G ≤ (2:ℝ)^Cbits) (hKmax : K ≤ (2:ℝ)^Kbits) :
    (N*s)^k*(G/s)^k*(K/(2:ℝ)^(2*k))^n ≤ 1/(2:ℝ)^(M*n) := by
  have hbase : (N*s)^k*(G/s)^k = (N*G)^k := by
    rw [← mul_pow,show (N*s)*(G/s)=N*G by field_simp <;> ring]
  rw [hbase]
  have hNG := mul_le_mul hNmax hGmax hG (by positivity)
  have hpowNG := pow_le_pow_left₀ (mul_nonneg hN.le hG) hNG k
  have hpowK : (K/(2:ℝ)^(2*k))^n ≤ ((2:ℝ)^Kbits/(2:ℝ)^(2*k))^n :=
    pow_le_pow_left₀ (div_nonneg hK (by positivity))
      (div_le_div_of_nonneg_right hKmax (by positivity)) n
  have hmid : (N*G)^k*(K/(2:ℝ)^(2*k))^n ≤
    ((2:ℝ)^n*(2:ℝ)^Cbits)^k * ((2:ℝ)^Kbits/(2:ℝ)^(2*k))^n :=
    mul_le_mul hpowNG hpowK (by positivity) (by positivity)
  apply hmid.trans
  rw [←pow_add,←pow_mul,div_pow,←pow_mul,←pow_mul,←mul_div_assoc,←pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hkBig := tail_dimension_large_enough params
  have hck := Nat.mul_le_mul_left Cbits (show k ≤ n by have hh := params.half; omega)
  have hbits := Nat.mul_le_mul_right n hkBig
  nlinarith

#print axioms finite_far_small_shell_tail
#print axioms tail_dimension_large_enough
#print axioms extreme_shell_normalized_tail

end
end Vu.StubbornFarFiniteTail
