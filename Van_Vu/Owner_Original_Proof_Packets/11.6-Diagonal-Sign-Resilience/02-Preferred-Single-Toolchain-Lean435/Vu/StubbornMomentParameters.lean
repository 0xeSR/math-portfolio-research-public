module

public import Vu.StubbornSelectedClassTail

@[expose] public section

/-! Fully explicit eventual integer parameter choice for the far-moment
entropy estimate. Only elementary binary logarithms and powers are
used. The moment dimension is even and of order A n/log₂ n. -/
namespace Vu.StubbornMomentParameters

open Vu.StubbornSelectedClassTail
open Vu.StubbornClassEntropyArithmetic
open Vu.StubbornClassAssembly

def momentMultiplier (M Cbits Kbits : ℕ) : ℕ := tailPenalty M Cbits Kbits+1

def largeBudget (A : ℕ) : ℕ := 3438*A
def lossThreshold (M Cbits Kbits : ℕ) : ℕ :=
  4*(largeBudget (momentMultiplier M Cbits Kbits)+tailPenalty M Cbits Kbits)

def remLinear (T : ℕ) : ℕ := 79*(T+4)+110
def remQuadratic (T : ℕ) : ℕ :=
  7*axisBudget T*(T+5)+79*(T+4)*(T+5)+68*(T+4)+76*(T+4)

def logThreshold (A T : ℕ) : ℕ :=
  16+1728*A+2*(6+remLinear T)*A+(2*remQuadratic T+67*axisBudget T+134)+(T+5)

def momentDimension (A n : ℕ) : ℕ := 2*((A*n)/(2*Nat.log 2 n))

theorem momentDimension_even (A n : ℕ) : Even (momentDimension A n) := by
  exact ⟨(A*n)/(2*Nat.log 2 n), by unfold momentDimension; ring⟩

theorem momentDimension_bounds (A n : ℕ) (hH : 0 < Nat.log 2 n) :
    momentDimension A n * Nat.log 2 n ≤ A*n ∧
      A*n < momentDimension A n * Nat.log 2 n + 2*Nat.log 2 n := by
  let H := Nat.log 2 n
  have hdiv := Nat.div_add_mod (A*n) (2*H)
  have hmod := Nat.mod_lt (A*n) (show 0 < 2*H by positivity)
  unfold momentDimension
  change 2*((A*n)/(2*H))*H ≤ A*n ∧ A*n < 2*((A*n)/(2*H))*H+2*H
  have he : 2*((A*n)/(2*H))*H + A*n%(2*H) = A*n := by
    calc
      _ = 2*H*((A*n)/(2*H)) + A*n%(2*H) := by ring
      _ = _ := hdiv
  omega

theorem smallRemainder_quadratic_bound (k H T L : ℕ) (hH : H ≤ L) (hL : 1 ≤ L) :
    smallRemainder k H T ≤ remLinear T*k+remQuadratic T*L^2 := by
  have hL2 : L ≤ L^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h4 : H+T+4 ≤ (T+5)*L := by
    have h := Nat.mul_le_mul_left (T+4) hL
    nlinarith
  have h3 : H+T+3 ≤ (T+4)*L := by
    have h := Nat.mul_le_mul_left (T+3) hL
    nlinarith
  have h1 : H+1 ≤ 2*L := by omega
  have h4' : H+T+4 ≤ (T+5)*L^2 := h4.trans (Nat.mul_le_mul_left _ hL2)
  have h3' : H+T+3 ≤ (T+4)*L^2 := h3.trans (Nat.mul_le_mul_left _ hL2)
  have hb := Nat.mul_le_mul_left (7*axisBudget T) h4'
  have h79 := Nat.mul_le_mul_left 79 (Nat.mul_le_mul h3 h4)
  have h34 := Nat.mul_le_mul_left 34 (Nat.mul_le_mul h3 h1)
  have h76 := Nat.mul_le_mul_left 76 h3'
  unfold smallRemainder remLinear remQuadratic
  nlinarith

lemma fourth_step (H : ℕ) (hH : 16 ≤ H) : (H+1)^4 ≤ 2*H^4 := by
  have h := Nat.pow_le_pow_left (show 16*(H+1) ≤ 17*H by omega) 4
  rw [mul_pow,mul_pow] at h
  norm_num at h
  omega

theorem fourth_le_two_pow (H : ℕ) (hH : 16 ≤ H) : H^4 ≤ 2^H := by
  induction H,hH using Nat.le_induction with
  | base => decide
  | succ H hH ih =>
    calc
      _ ≤ 2*H^4 := fourth_step H hH
      _ ≤ 2*2^H := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

theorem const_fourth_le_two_pow (n : ℕ) (hn : 32 ≤ n) :
    112*n^4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 112*(2*n^4) := Nat.mul_le_mul_left 112 (fourth_step n (by omega))
      _ = 2*(112*n^4) := by ring
      _ ≤ 2*2^n := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

/-- The polynomial number of classes is at most 2^n once n is large,
so one extra binary-exponential unit absorbs the whole class union. -/
theorem class_union_factor_le_two_pow (n k : ℕ) (hn : 32 ≤ n) (hk : k ≤ n)
    (hL : Nat.clog 2 k+3 ≤ k) :
    (4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1) ≤ 2^n := by
  have h1 : 4*k ≤ 4*n := by omega
  have h2 : k+1 ≤ 2*n := by omega
  have h3 : k+slackLengthMax k+1 ≤ 7*n := by
    unfold slackLengthMax
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2) h3
  exact h.trans (by
    rw [show (4*n)*(2*n)*(2*n)*(7*n)=112*n^4 by ring]
    exact const_fourth_le_two_pow n hn)

private theorem scaled_k_bound (a k n H m : ℕ)
    (ha : 0 < a) (hUpper : k*H ≤ a*n) (hH : m*a ≤ H) :
    m*k ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*(m*k) = k*(m*a) := by ring
    _ ≤ k*H := Nat.mul_le_mul_left k hH
    _ ≤ a*n := hUpper

private theorem k_lower_from_product (a k n H J : ℕ)
    (ha : 0 < a) (hH : 0 < H) (hLower : a*n < k*H+2*H)
    (hJ : (J+2)*H ≤ n) : J ≤ k := by
  have hn_a := Nat.le_mul_of_pos_left n ha
  have hh : (J+2)*H ≤ (k+2)*H := by
    conv_rhs => rw [Nat.add_mul]
    exact (hJ.trans hn_a).trans hLower.le
  have he := Nat.le_of_mul_le_mul_right hh hH
  omega

private theorem n_le_k_sq (a k n H : ℕ) (ha : 0 < a)
    (hLower : a*n < k*H+2*H) (hH : 0 < H) (h2H : 2*H ≤ k) : n ≤ k^2 := by
  have hn_a := Nat.le_mul_of_pos_left n ha
  have hk2 : 2 ≤ k := by omega
  have hp := Nat.mul_le_mul_left (k+2) h2H
  have hs := Nat.mul_le_mul_right k hk2
  have hh : (k+2)*H ≤ k^2 := by nlinarith only [hp,hs]
  rw [Nat.add_mul] at hh
  exact (hn_a.trans hLower.le).trans hh

private theorem largeCost_of_upper (a k n H Hn : ℕ)
    (hUpper : k*Hn ≤ a*n) (hH : H ≤ Hn) (hHn : 0 < Hn) :
    636*k*H+2802*k ≤ largeBudget a*n := by
  have h1 := Nat.mul_le_mul_left 636 ((Nat.mul_le_mul_left k hH).trans hUpper)
  have h2 := Nat.mul_le_mul_left 2802 ((Nat.le_mul_of_pos_right k hHn).trans hUpper)
  calc
    _ = 636*(k*H)+2802*k := by ring
    _ ≤ 636*(a*n)+2802*(a*n) := Nat.add_le_add h1 h2
    _ = _ := by unfold largeBudget; ring

private theorem smallCost_of_bounds (P a k n H Hn T : ℕ)
    (ha : a=P+1) (hHn : 0 < Hn)
    (hLower : a*n < k*Hn+2*Hn)
    (hrem : smallRemainder k H T ≤ remLinear T*k+remQuadratic T*Hn^2)
    (hlinear : 2*(6+remLinear T)*k ≤ n)
    (hquad : (2*remQuadratic T+67*axisBudget T+134)*Hn^2 ≤ n) :
    2*(P*n+6*k+smallRemainder k H T)+67*axisBudget T*Hn ≤67*k*Hn := by
  let R := smallRemainder k H T
  let B := axisBudget T
  let C := remLinear T
  let D := remQuadratic T
  change R ≤ C*k+D*Hn^2 at hrem
  change 2*(6+C)*k ≤ n at hlinear
  change (2*D+67*B+134)*Hn^2 ≤ n at hquad
  have hHn2 : Hn ≤ Hn^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hHn
  have hbcharge := Nat.mul_le_mul_left (67*B+134) hHn2
  have hh : 2*(P*n+6*k+R)+67*B*Hn+134*Hn ≤ (2*P+2)*n := by
    calc
      _ = (2*P*n+12*k+2*R)+(67*B+134)*Hn := by ring
      _ ≤ (2*P*n+12*k+2*(C*k+D*Hn^2))+(67*B+134)*Hn^2 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hrem) _) hbcharge
      _ = 2*P*n+2*(6+C)*k+(2*D+67*B+134)*Hn^2 := by ring
      _ ≤ 2*P*n+n+n := by omega
      _ = _ := by ring
  have hh' : (2*P+2)*n ≤ 67*a*n := Nat.mul_le_mul_right n (by omega)
  have hh'' : 67*a*n < 67*k*Hn+134*Hn := by
    calc
      _ = 67*(a*n) := by ring
      _ < 67*(k*Hn+2*Hn) := Nat.mul_lt_mul_of_pos_left hLower (by decide)
      _ = _ := by ring
  have hh''' := (hh.trans hh').trans hh''.le
  change 2*(P*n+6*k+R)+67*B*Hn ≤_
  omega

set_option maxHeartbeats 700000 in
/-- Explicit eventual even moment dimension, all finite entropy
conditions, sqrt bound, far cutoff and polynomial union bound. -/
theorem eventual_tail_conditions (M Cbits Kbits n : ℕ)
    (hnlarge : 2^(logThreshold (momentMultiplier M Cbits Kbits) (lossThreshold M Cbits Kbits)) ≤ n) :
    let a := momentMultiplier M Cbits Kbits
    let T := lossThreshold M Cbits Kbits
    let k := momentDimension a n
    TailConditions n k M Cbits Kbits (largeBudget a) T ∧ Even k ∧ n ≤ k^2 ∧
      2^T+1 ≤ n^3 ∧ (4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1) ≤ 2^n := by
  let P := tailPenalty M Cbits Kbits
  let a := momentMultiplier M Cbits Kbits
  let T := lossThreshold M Cbits Kbits
  let A := largeBudget a
  let Hn := Nat.log 2 n
  let k := momentDimension a n
  let H := Nat.clog 2 k
  let B := axisBudget T
  let R := smallRemainder k H T
  have ha : a = P+1 := rfl
  have haPos : 0 < a := by omega
  have hn : 0 < n := (by positivity : 0 < 2^(logThreshold a T)).trans_le hnlarge
  have hHn : logThreshold a T ≤ Hn := Nat.le_log_of_pow_le (by decide) hnlarge
  have hthreshold : 16+1728*a+2*(6+remLinear T)*a+
      (2*remQuadratic T+67*B+134)+(T+5) ≤ Hn := hHn
  have hH16 : 16 ≤ Hn := by omega
  have hHpos : 0 < Hn := by omega
  have hHa : 1728*a ≤ Hn := by omega
  have hHlin : 2*(6+remLinear T)*a ≤ Hn := by omega
  have hHquad : 2*remQuadratic T+67*B+134 ≤ Hn := by omega
  have hHT : T+5 ≤ Hn := by omega
  obtain ⟨hUpper,hLower⟩ := momentDimension_bounds a n hHpos
  change k*Hn ≤ a*n at hUpper
  change a*n < k*Hn+2*Hn at hLower
  have hksmall : 4*(432*k) ≤ n := by
    have h := scaled_k_bound a k n Hn 1728 haPos hUpper hHa
    omega
  have hhalf : 2*k ≤ n := by omega
  have hH : H ≤ Hn := moment_clog_le n k hhalf
  have hHpow : Hn^4 ≤ n := (fourth_le_two_pow Hn hH16).trans (Nat.pow_log_le_self 2 hn.ne')
  have hH2 : 3 ≤ Hn^2 := by
    have hh := Nat.pow_le_pow_left hH16 2
    norm_num at hh
    omega
  have hHn2 : Hn ≤ Hn^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hHpos
  have hTprod : (Hn+T+5)*Hn ≤ n := by
    calc
      _ ≤ (2*Hn)*Hn := Nat.mul_le_mul_right Hn (by omega)
      _ = 2*Hn^2 := by ring
      _ ≤ Hn^2*Hn^2 := Nat.mul_le_mul_right _ (by omega)
      _ = Hn^4 := by ring
      _ ≤ n := hHpow
  have hlength0 : Hn+T+3 ≤ k := by
    have hh : (Hn+T+3+2)*Hn ≤ n := by
      rw [show Hn+T+3+2=Hn+T+5 by omega]; exact hTprod
    exact k_lower_from_product a k n Hn (Hn+T+3) haPos hHpos hLower hh
  have hlength : H+T+3 ≤ k := by omega
  have hk : 0 < k := by omega
  have hLargeCost := largeCost_of_upper a k n H Hn hUpper hH hHpos
  have hLargeT : 4*(A+P) ≤ 3*(T+1) := by
    change 4*(A+P) ≤ 3*(4*(A+P)+1)
    omega
  have hrem : R ≤ remLinear T*k+remQuadratic T*Hn^2 :=
    smallRemainder_quadratic_bound k H T Hn hH (by omega)
  have hlinear : 2*(6+remLinear T)*k ≤ n := scaled_k_bound a k n Hn
    (2*(6+remLinear T)) haPos hUpper hHlin
  have hquad : (2*remQuadratic T+67*B+134)*Hn^2 ≤ n := by
    calc
      _ ≤ Hn*Hn^2 := Nat.mul_le_mul_right _ hHquad
      _ ≤ Hn^2*Hn^2 := Nat.mul_le_mul_right _ hHn2
      _ = Hn^4 := by ring
      _ ≤ n := hHpow
  have hSmallCost := smallCost_of_bounds P a k n H Hn T ha hHpos hLower hrem hlinear hquad
  have hCond : TailConditions n k M Cbits Kbits A T :=
    ⟨hn,hk,hhalf,hksmall,hLargeCost,hLargeT,hlength,hSmallCost⟩
  have h2Hprod : (2*Hn+2)*Hn ≤ n := by
    calc
      _ ≤ (3*Hn)*Hn := Nat.mul_le_mul_right Hn (by omega)
      _ = 3*Hn^2 := by ring
      _ ≤ Hn^2*Hn^2 := Nat.mul_le_mul_right _ hH2
      _ = Hn^4 := by ring
      _ ≤ n := hHpow
  have h2H : 2*Hn ≤ k := k_lower_from_product a k n Hn (2*Hn) haPos hHpos hLower h2Hprod
  have hn_sqrt := n_le_k_sq a k n Hn haPos hLower hHpos h2H
  have hn32 : 32 ≤ n := by
    have hh := Nat.pow_le_pow_left hH16 4
    norm_num at hh
    omega
  have hcut : 2^T+1 ≤ n^3 := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show T≤Hn by omega)
    have hp := Nat.pow_log_le_self 2 hn.ne'
    calc
      _ ≤ n+1 := Nat.add_le_add_right (hh.trans hp) _
      _ ≤ 2*n := by omega
      _ ≤ n^2*n := Nat.mul_le_mul_right n (by nlinarith)
      _ = n^3 := by ring
  have hpoly := class_union_factor_le_two_pow n k hn32 (by omega) (show H+3≤k by omega)
  exact ⟨hCond,momentDimension_even a n,hn_sqrt,hcut,hpoly⟩

#print axioms momentDimension_bounds
#print axioms smallRemainder_quadratic_bound
#print axioms fourth_le_two_pow
#print axioms class_union_factor_le_two_pow
#print axioms eventual_tail_conditions

end Vu.StubbornMomentParameters
