module

public import Vu.StubbornSlackClassCount

@[expose] public section

/-! Exact integer entropy budgets for the small- and large-loss
regimes, replacing the earlier 30/32 constants by the verified 36/17
eight-base constants. -/
namespace Vu.StubbornClassEntropyArithmetic

open Vu.StubbornSubspaceEntropy Vu.StubbornSlackClassCount

theorem clog_double_bound {k L : ℕ} (hL : L ≤ k) :
    Nat.clog 2 (k+L) ≤ Nat.clog 2 k+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr
  rw [pow_succ]
  have h := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) k
  omega

theorem clog_six_bound {k L : ℕ} (hL : k+L ≤ 6*k) :
    Nat.clog 2 (k+L) ≤ Nat.clog 2 k+3 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr
  rw [pow_add]
  norm_num
  have h := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) k
  omega

/-- In the bounded u+j regime the leading coefficient is 113/2=56.5
times d·ceil(log₂ k), with all finite remainder terms explicit. -/
theorem small_loss_entropy_bound (k r L r' u j T B : ℕ)
    (hrk : r ≤ k) (hrr' : r ≤ r') (hr' : r' ≤ r+L)
    (hL : L ≤ Nat.clog 2 k+j+3) (hLk : L ≤ k)
    (hsmall : u+j ≤ T) (hcodim : r ≤ (k-r)+B) :
    let H := Nat.clog 2 k
    2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤
      113*(k-r)*H + (79*(T+4)+110)*k + 7*B*(H+T+4)
      +79*(H+T+3)*(H+T+4)+34*(H+T+3)*(H+1)+76*(H+T+3) := by
  let H := Nat.clog 2 k
  let d := k-r
  change 2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤ _
  have hbase := slack_rank_entropy_bound k r L r' u hrk hrr' hr'
  change 2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤
    (72*d+7*r+79*L)*(u+1+L)+34*(d+L)*Nat.clog 2 (k+L)+76*(k+L) at hbase
  have hprod := Nat.mul_le_mul (show 72*d+7*r+79*L ≤ 79*d+7*B+79*L by omega)
    (show u+1+L ≤ H+T+4 by omega)
  have hlog := Nat.mul_le_mul_left (34*(d+L)) (clog_double_bound hLk)
  change 34*(d+L)*Nat.clog 2 (k+L) ≤ 34*(d+L)*(H+1) at hlog
  have hL' : L ≤ H+T+3 := by omega
  have hd : d ≤ k := Nat.sub_le _ _
  have hc := Nat.mul_le_mul_left (79*(T+4)+34) hd
  have hL1 := Nat.mul_le_mul_right (H+T+4) (Nat.mul_le_mul_left 79 hL')
  have hL2 := Nat.mul_le_mul_right (H+1) (Nat.mul_le_mul_left 34 hL')
  have hL3 := Nat.mul_le_mul_left 76 hL'
  calc
    _ ≤ (72*d+7*r+79*L)*(u+1+L)+34*(d+L)*Nat.clog 2 (k+L)+76*(k+L) := hbase
    _ ≤ (79*d+7*B+79*L)*(H+T+4)+34*(d+L)*(H+1)+76*(k+L) := by omega
    _ = 113*d*H + (79*(T+4)+34)*d+76*k + 7*B*(H+T+4)
      +79*L*(H+T+4)+34*L*(H+1)+76*L := by ring
    _ ≤ 113*d*H + (79*(T+4)+34)*k+76*k + 7*B*(H+T+4)
      +79*(H+T+3)*(H+T+4)+34*(H+T+3)*(H+1)+76*(H+T+3) := by omega
    _ = _ := by dsimp [d,H]; ring

/-- In the unbounded u+j regime the entire doubled entropy is at most
432 k(u+j)+636 k ceil(log₂ k)+2796k. -/
theorem large_loss_entropy_bound (k r L r' u j : ℕ)
    (hrk : r ≤ k) (hrr' : r ≤ r') (hr' : r' ≤ r+L)
    (hL : L ≤ Nat.clog 2 k+j+3) (hLk : k+L ≤ 6*k) :
    2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤
      432*k*(u+j)+636*k*Nat.clog 2 k+2796*k := by
  let N := k+L
  let H := Nat.clog 2 k
  let d' := N-r'
  let v := u+1+r'-r
  have hN : r' ≤ N := by omega
  have hbase := entropyExponent8_doubled_bound N r' v hN
  change 2*entropyExponent8 N r' v ≤
    (72*d'+7*r')*v+34*d'*Nat.clog 2 d'+10*r'+76*d' at hbase
  have hcoef : 72*d'+7*r' ≤432*k := by omega
  have hv : v ≤ u+j+H+4 := by omega
  have hprod := Nat.mul_le_mul hcoef hv
  have hlog : Nat.clog 2 d' ≤ H+3 :=
    (Nat.clog_mono_right 2 (Nat.sub_le _ _)).trans (clog_six_bound hLk)
  have hlogcoef : 34*d' ≤ 204*k := by omega
  have hlogprod := Nat.mul_le_mul hlogcoef hlog
  have hconst : 10*r'+76*d' ≤456*k := by omega
  change 2*entropyExponent8 N r' v ≤ _
  calc
    _ ≤ (72*d'+7*r')*v+34*d'*Nat.clog 2 d'+10*r'+76*d' := hbase
    _ ≤ 432*k*(u+j+H+4)+204*k*(H+3)+456*k := by omega
    _ = _ := by dsimp [H]; ring

/-- The ceil-log of the moment dimension is no larger than the floor-log
of the original n once k ≤ n/2. -/
theorem moment_clog_le (n k : ℕ) (hk : 2*k ≤ n) :
    Nat.clog 2 k ≤ Nat.log 2 n := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rw [Nat.succ_eq_add_one,pow_succ] at h
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr
  omega

/-- Large-loss exponent deficit: after paying an O(k log k) entropy
budget, the factor (2u+j)n dominates all entropy cost. -/
theorem large_loss_exponent_deficit (n k d E u j H A M : ℕ)
    (hd : d ≤ k) (hE : 2*E ≤ 432*k*(u+j)+636*k*H+2796*k)
    (hk : 4*(432*k) ≤ n) (hcost : 636*k*H+2802*k ≤ A*n)
    (hloss : 4*(A+M) ≤ 3*(u+j)) :
    6*d+2*E+M*n ≤ (2*u+j)*n := by
  have hcharge := Nat.mul_le_mul_right (u+j) hk
  have htail := Nat.mul_le_mul_right n hloss
  have hsum : 4*(6*d+2*E+M*n) ≤ 4*(u+j)*n := by
    nlinarith
  have hfinal : 4*(u+j)*n ≤ 4*((2*u+j)*n) := by
    have hUJ : u+j ≤ 2*u+j := by omega
    calc
      _ ≤ (4*(2*u+j))*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 hUJ)
      _ = _ := by ring
  omega

/-- Small-loss exponent deficit with explicit residual budget R:
113 d H is the doubled entropy cost and the Gaussian/density factor
provides 180 d floor(log₂ n). -/
theorem small_loss_exponent_deficit (n d E H Hn R M : ℕ)
    (hE : 2*E ≤ 113*d*H+R) (hH : H ≤ Hn)
    (hbudget : M*n+6*d+R ≤ 67*d*Hn) :
    6*d+2*E+M*n ≤ 180*d*Hn := by
  have h := Nat.mul_le_mul_left (113*d) hH
  nlinarith

/-- The N≤2^n/n^90 assumption converted to an exact integer binary
denominator; the floor logarithm avoids any real logarithm in Lean. -/
theorem scale_bound_binary (n : ℕ) (hn : 0 < n) (N : ℝ)
    (hN : N/(2:ℝ)^n ≤ 1/(n:ℝ)^90) :
    N/(2:ℝ)^n ≤ 1/(2:ℝ)^(90*Nat.log 2 n) := by
  have h : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2^(Nat.log 2 n)) h 90
  apply hN.trans
  rw [Nat.mul_comm, pow_mul]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp

/-- Exact squared normalized class factor, with the half shell exponent
carried by √2 and removed by squaring. Here x=N/2^n and q=s/k. -/
noncomputable def classFactor (C K x q : ℝ) (n d r u j E : ℕ) : ℝ :=
  C*(8:ℝ)^d*(2:ℝ)^E*x^d*q^r*(K/((2:ℝ)^u*(Real.sqrt 2)^j))^n

theorem classFactor_square_bound (C K x q : ℝ) (n d r u j E H : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (hxmax : x ≤ 1/(2:ℝ)^(90*H))
    (hq : 0 ≤ q) (hqmax : q ≤ 1) :
    (classFactor C K x q n d r u j E)^2 ≤
      C^2*K^(2*n)*(2:ℝ)^(6*d+2*E)/(2:ℝ)^(180*d*H+(2*u+j)*n) := by
  classical
  let X : ℝ := 1/(2:ℝ)^(90*H)
  let K' : ℝ := K/((2:ℝ)^u*(Real.sqrt 2)^j)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hxd : x^d ≤ X^d := pow_le_pow_left₀ hx hxmax _
  have hqr : q^r ≤ 1 := pow_le_one₀ hq hqmax
  have hf : classFactor C K x q n d r u j E ≤ C*(8:ℝ)^d*(2:ℝ)^E*X^d*1*K'^n := by
    unfold classFactor
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hxd (by positivity)) hqr (by positivity)
      (by positivity)) (by positivity)
  have hF : 0 ≤ classFactor C K x q n d r u j E := by unfold classFactor; positivity
  have h8 : ((8:ℝ)^d)^2 = (2:ℝ)^(6*d) := by
    rw [show (8:ℝ) = 2^3 by norm_num,←pow_mul,←pow_mul]
    congr 1
    ring
  have hE2 : ((2:ℝ)^E)^2 = (2:ℝ)^(2*E) := by rw [←pow_mul,Nat.mul_comm]
  have hX2 : (X^d)^2 = 1/(2:ℝ)^(180*d*H) := by
    dsimp [X]
    rw [←pow_mul,one_div_pow,←pow_mul]
    congr 2
    ring
  have hK2 : (K'^n)^2 = K^(2*n)/(2:ℝ)^((2*u+j)*n) := by
    dsimp [K']
    rw [←pow_mul,div_pow,mul_pow,←pow_mul,←pow_mul]
    have hj2 : (Real.sqrt 2)^(j*(n*2)) = (2:ℝ)^(j*n) := by
      rw [show j*(n*2)=2*(j*n) by ring,pow_mul,Real.sq_sqrt (by norm_num)]
    rw [hj2,←pow_add]
    congr 2 <;> ring
  calc
    _ ≤ (C*(8:ℝ)^d*(2:ℝ)^E*X^d*1*K'^n)^2 := pow_le_pow_left₀ hF hf _
    _ = C^2*((8:ℝ)^d)^2*((2:ℝ)^E)^2*(X^d)^2*(K'^n)^2 := by ring
    _ = _ := by
      rw [h8,hE2,hX2,hK2,pow_add (2:ℝ) (6*d) (2*E),
        pow_add (2:ℝ) (180*d*H) ((2*u+j)*n)]
      field_simp

/-- If the exact exponent deficit is at least Mn, the squared class
factor is bounded by C²K^(2n) 2^(-Mn). -/
theorem classFactor_square_tail (C K x q : ℝ) (n d r u j E H M : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (hxmax : x ≤ 1/(2:ℝ)^(90*H))
    (hq : 0 ≤ q) (hqmax : q ≤ 1)
    (hdeficit : 6*d+2*E+M*n ≤ 180*d*H+(2*u+j)*n) :
    (classFactor C K x q n d r u j E)^2 ≤ C^2*K^(2*n)/(2:ℝ)^(M*n) := by
  apply (classFactor_square_bound C K x q n d r u j E H hC hK hx hxmax hq hqmax).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp : (2:ℝ)^(6*d+2*E)*(2:ℝ)^(M*n) ≤ (2:ℝ)^(180*d*H+(2*u+j)*n) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) hdeficit
  calc
    _ = C^2*K^(2*n)*((2:ℝ)^(6*d+2*E)*(2:ℝ)^(M*n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Direct exponential class bound, after paying explicit constants
C≤2^Cbits and K≤2^Kbits. A deficit of 2 M n plus these bits gives
classFactor≤2^(-M n), with no analytic logarithms. -/
theorem classFactor_exponential_tail (C K x q : ℝ) (n d r u j E H M Cbits Kbits : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (hxmax : x ≤ 1/(2:ℝ)^(90*H))
    (hq : 0 ≤ q) (hqmax : q ≤ 1) (hCmax : C ≤ (2:ℝ)^Cbits) (hKmax : K ≤ (2:ℝ)^Kbits)
    (hdeficit : 6*d+2*E+2*Cbits+2*Kbits*n+2*M*n ≤ 180*d*H+(2*u+j)*n) :
    classFactor C K x q n d r u j E ≤ 1/(2:ℝ)^(M*n) := by
  have hF : 0 ≤ classFactor C K x q n d r u j E := by unfold classFactor; positivity
  apply (sq_le_sq₀ hF (by positivity)).mp
  apply (classFactor_square_bound C K x q n d r u j E H hC hK hx hxmax hq hqmax).trans
  rw [one_div_pow,←pow_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  let D := 180*d*H+(2*u+j)*n
  have hc2 := pow_le_pow_left₀ hC hCmax 2
  have hk2 := pow_le_pow_left₀ hK hKmax (2*n)
  have hnum : C^2*K^(2*n)*(2:ℝ)^(6*d+2*E)*((2:ℝ)^(M*n*2)) ≤
      (2:ℝ)^(6*d+2*E+2*Cbits+2*Kbits*n+2*M*n) := by
    calc
      _ ≤ ((2:ℝ)^Cbits)^2*((2:ℝ)^Kbits)^(2*n)*(2:ℝ)^(6*d+2*E)*(2:ℝ)^(M*n*2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hc2 hk2 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
        rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
        congr 1
        ring
  change _ ≤ 1*(2:ℝ)^D
  rw [one_mul]
  exact hnum.trans (pow_le_pow_right₀ (by norm_num) hdeficit)

#print axioms clog_double_bound
#print axioms clog_six_bound
#print axioms small_loss_entropy_bound
#print axioms large_loss_entropy_bound
#print axioms large_loss_exponent_deficit
#print axioms small_loss_exponent_deficit
#print axioms scale_bound_binary
#print axioms classFactor_square_tail
#print axioms classFactor_exponential_tail

end Vu.StubbornClassEntropyArithmetic
