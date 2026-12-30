module

public import Vu.StubbornClassEntropyArithmetic
public import Vu.StubbornSelectedCodimension

@[expose] public section

/-! The actual selected-class exponential estimate, with explicit
integer parameter conditions that are subsequently shown eventual. -/
namespace Vu.StubbornSelectedClassTail

open Module Finset
open Vu.StubbornClassEntropyArithmetic
open Vu.StubbornClassAssembly
open Vu.StubbornSelectedCodimension
open Vu.StubbornSubspaceEntropy
open Vu.StubbornShellSelection
noncomputable section

variable {k : ℕ}

def tailPenalty (M Cbits Kbits : ℕ) : ℕ := 2*(Cbits+Kbits+M)
def axisBudget (T : ℕ) : ℕ := 18*4^(T+1)
def smallRemainder (k H T : ℕ) : ℕ :=
  (79*(T+4)+110)*k + 7*axisBudget T*(H+T+4)
      +79*(H+T+3)*(H+T+4)+34*(H+T+3)*(H+1)+76*(H+T+3)

/-- Finite conditions sufficient to give every realized small-shell class
the majorant 2^(-M n), including the unbounded density-loss regime. -/
structure TailConditions (n k M Cbits Kbits A T : ℕ) : Prop where
  hn : 0 < n
  hk : 0 < k
  half : 2*k ≤ n
  ksmall : 4*(432*k) ≤ n
  largeCost : 636*k*Nat.clog 2 k+2802*k ≤ A*n
  largeThreshold : 4*(A+tailPenalty M Cbits Kbits) ≤ 3*(T+1)
  length : Nat.clog 2 k+T+3 ≤ k
  smallCost :
    2*(tailPenalty M Cbits Kbits*n+6*k+smallRemainder k (Nat.clog 2 k) T)
      +67*axisBudget T*Nat.log 2 n ≤ 67*k*Nat.log 2 n

/-- A realized small grid class has an exponentially small normalized
moment majorant, under the explicit finite tail conditions. -/
theorem selected_classMajorant_tail {n M Cbits Kbits A T : ℕ}
    (params : TailConditions n k M Cbits Kbits A T)
    (N s C c cutoffA : ℝ) (hN : 0 < N) (hs : 0 < s) (hC : 0 ≤ C) (hc : 0 < c)
    (hNmax : N/(2:ℝ)^n ≤ 1/(n:ℝ)^90) (hsmax : s ≤ (k:ℝ))
    (hCmax : C ≤ (2:ℝ)^Cbits) (hKmax : kernelConstant c ≤ (2:ℝ)^Kbits)
    (hFarCutoff : (2:ℝ)^T+1 ≤ cutoffA)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (hfar : ∀ i, cutoffA/N < |theta i|)
    (hsmall : selectedShell params.hk t < 4*k) :
    classMajorant n N s C (kernelConstant c) (gridClassLabel params.hk t) ≤ 1/(2:ℝ)^(M*n) := by
  let j := selectedShell params.hk t
  let r := selectedRank params.hk t
  let u := selectedLoss params.hk t
  let r' := selectedAugRank params.hk t
  let L := selectedBits params.hk t+2
  let d := k-r
  let E := entropyExponent8 (k+L) r' (u+1+r'-r)
  let H := Nat.clog 2 k
  let Hn := Nat.log 2 n
  let P := tailPenalty M Cbits Kbits
  let B := axisBudget T
  let R := smallRemainder k H T
  have hrk : r ≤ k := selectedRank_le params.hk t
  have hrr : r ≤ r' := (selectedAugRank_bounds params.hk t).1
  have hr'L : r' ≤ r+L := (selectedAugRank_bounds params.hk t).2
  have hd : d ≤ k := Nat.sub_le _ _
  have hL : L ≤ H+j+3 := slack_length_le params.hk j
  have hLk : k+L ≤ 6*k := by
    have hlen := params.length
    change H+T+3 ≤ k at hlen
    change j < 4*k at hsmall
    omega
  have hbits : 2*Cbits+2*Kbits*n+2*M*n ≤ P*n := by
    have hh : 2*Cbits ≤ (2*Cbits)*n := Nat.le_mul_of_pos_right _ params.hn
    dsimp [P,tailPenalty]
    nlinarith
  have hDef : 6*d+2*E+P*n ≤ 180*d*Hn+(2*u+j)*n := by
    by_cases hLoss : u+j ≤ T
    · have hLsmall : L ≤ k := by
        have hlen := params.length
        change H+T+3 ≤ k at hlen
        omega
      have hcodim : r ≤ d+B :=
        selected_bounded_loss_rank params.hk N cutoffA hN T hFarCutoff t theta hcell hfar hLoss
      have hE : 2*E ≤ 113*d*H+R := by
        have hh := small_loss_entropy_bound k r L r' u j T B hrk hrr hr'L hL hLsmall hLoss hcodim
        dsimp [E,R,smallRemainder]
        change 2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤
          113*d*H + (79*(T+4)+110)*k + 7*B*(H+T+4)
          +79*(H+T+3)*(H+T+4)+34*(H+T+3)*(H+1)+76*(H+T+3) at hh
        dsimp [B] at hh
        nlinarith
      have hH : H ≤ Hn := moment_clog_le n k params.half
      have hdk : k ≤ 2*d+B := by omega
      have hdk' := Nat.mul_le_mul_right Hn (Nat.mul_le_mul_left 67 hdk)
      have hbudget := params.smallCost
      change 2*(P*n+6*k+R)+67*B*Hn ≤ 67*k*Hn at hbudget
      have hbudget' : P*n+6*d+R ≤ 67*d*Hn := by
        nlinarith
      have hh := small_loss_exponent_deficit n d E H Hn R P hE hH hbudget'
      omega
    · have hE : 2*E ≤ 432*k*(u+j)+636*k*H+2796*k :=
        large_loss_entropy_bound k r L r' u j hrk hrr hr'L hL hLk
      have hth := params.largeThreshold
      change 4*(A+P) ≤ 3*(T+1) at hth
      have ht : 4*(A+P) ≤ 3*(u+j) := by omega
      have hh := large_loss_exponent_deficit n k d E u j H A P hd hE params.ksmall
        params.largeCost ht
      omega
  have hDefBits : 6*d+2*E+2*Cbits+2*Kbits*n+2*M*n ≤
      180*d*Hn+(2*u+j)*n := by omega
  have hNbinary := scale_bound_binary n params.hn N hNmax
  have hq : s/(k:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast params.hk : (0:ℝ)<(k:ℝ))).mpr hsmax
  have hTail := classFactor_exponential_tail C (kernelConstant c) (N/(2:ℝ)^n) (s/(k:ℝ))
    n d r u j E Hn M Cbits Kbits hC (kernelConstant_nonneg c hc)
    (by positivity) hNbinary (by positivity) hq hCmax hKmax hDefBits
  obtain ⟨hj,hr,hu,hr'⟩ := gridClassLabel_spec params.hk t hsmall
  unfold classMajorant
  rw [hj,hr,hu,hr']
  exact hTail

#print axioms selected_classMajorant_tail

end
end Vu.StubbornSelectedClassTail
