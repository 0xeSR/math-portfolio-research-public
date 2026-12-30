import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace SharedBathCore
noncomputable section
theorem joint_failure_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι→ℝ) (a : Finset ι→ℝ) (z : ℝ) (hz : 1≤z)
    (h : ∀ S,a S≤∏ i∈S,p i) :
    ∑ S∈(Finset.univ:Finset ι).powerset,(z-1)^S.card*a S ≤
      ∑ S∈(Finset.univ:Finset ι).powerset,(z-1)^S.card*∏ i∈S,p i := by
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_left (h S) (pow_nonneg (sub_nonneg.mpr hz) _)

theorem finite_product_domination {ι : Type*} [Fintype ι] (μ ν stat : ι→ℝ) (C : ℝ)
    (h : ∀ i,μ i≤C*ν i) (hs : ∀ i,0≤stat i) :
    ∑ i,μ i*stat i≤C*(∑ i,ν i*stat i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (hs i)

theorem modal_mass {ι : Type*} [Fintype ι] (p : ι→ℝ) (j : ι)
    (h1 : ∑ i,p i=1) (hmode : ∀ i,p i≤p j) (hc : (Fintype.card ι:ℝ)>0) :
    1/(Fintype.card ι:ℝ)≤p j := by
  apply (div_le_iff₀ hc).2
  calc
    1 = ∑ i,p i := h1.symm
    _ ≤ ∑ _i:ι,p j := Finset.sum_le_sum (fun i _=>hmode i)
    _ = p j*(Fintype.card ι:ℝ) := by simp [mul_comm]

theorem conditioning_domination (μ ν mass C : ℝ) (hν : 0≤ν) (hm : 0<mass)
    (h : μ=ν/mass) (hc : 1≤C*mass) : μ≤C*ν := by
  rw [h]
  apply (div_le_iff₀ hm).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hν]

theorem binomial_mode_ratio_up (n w j : ℝ) (hw : 0≤w) (hn : w≤n) (hj : w≤j) :
    (n-j)*w ≤ (j+1)*(n-w) := by
  have H : 0≤n := hw.trans hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) H]

theorem binomial_mode_ratio_down (n w j : ℝ) (hw : 0≤w) (hj : j+1≤w) (hn : w≤n) :
    (j+1)*(n-w)≤(n-j)*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hn)]

theorem pilot_added_noise (p t q : ℝ) (h : q*(1-4*t/3)=p-t) :
    t+q*(1-4*t/3)=p := by linarith

theorem pilot_parameter_error (t th q p : ℝ) (h : q*(1-4*th/3)=p-th) :
    t+q*(1-4*t/3)-p=(t-th)*(1-4*q/3) := by nlinarith

theorem pilot_q_feasible (p th : ℝ) (_hp : 0≤p) (hp1 : p≤1/4)
    (hth : 0≤th) (hth1 : th≤p) :
    0≤(p-th)/(1-4*th/3) ∧ (p-th)/(1-4*th/3)≤p := by
  have hd : 0<1-4*th/3 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hth1) hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hth (show 0≤1-4*p/3 by linarith)]

theorem pilot_error_contraction (t th q : ℝ) (hq : 0≤q) (hq1 : q≤1/4) :
    |(t-th)*(1-4*q/3)|≤|t-th| := by
  rw [abs_mul,abs_of_nonneg (show 0≤1-4*q/3 by linarith)]
  nlinarith [mul_nonneg (abs_nonneg (t-th)) hq]

theorem bad_blocks_bound (δ B k W : ℝ) (hk : 0≤k) (h : W≤δ*B) :
    k*W≤δ*(k*B) := by
  have H:=mul_le_mul_of_nonneg_left h hk
  nlinarith

theorem twirl_linear_seed_error (ε ξ : ℝ) (h : ε≤ξ) : ε+3*ξ≤4*ξ := by linarith
theorem seed_log_power (n c : ℝ) :
    Real.exp (2*c*n)=Real.exp (c*n)^2 := by rw [←Real.exp_nsmul]; congr 1; norm_num; ring

theorem angular_initial_weight (s c p d : ℝ) (_hs : 0<s) (hc : 0<c)
    (_h : s^2+c^2=1) :
    p-d*(s/c)+(d/(s*c))*s^2=p := by field_simp [_hs.ne',hc.ne'];ring

theorem angular_nonnegative (s c p d : ℝ) (hc : 0<c) (h : d*s≤p*c) :
    0≤p-d*(s/c) := by
  have H : d*(s/c)≤p := by
    rw [←mul_div_assoc]; exact (div_le_iff₀ hc).2 h
  linarith

theorem angular_derivative_square (a b c s d g : ℝ) (_hc : 0<c) (_hs : 0<s)
    (hd : 0≤d) (hg : 0≤g) :
    -(d*g)*(a/c-b/s)^2≤0 := by nlinarith [mul_nonneg (mul_nonneg hd hg) (sq_nonneg (a/c-b/s))]

theorem correlated_order_example (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    ε^8<ε^4 := by
  have h : ε^4<1 := by
    have H:=pow_lt_pow_left₀ he1 he.le (by norm_num : (4:ℕ)≠0)
    simpa using H
  have hpos : 0<ε^4 := by positivity
  nlinarith [mul_lt_mul_of_pos_left h hpos]

theorem pilot_exponent_scale (n h lam η : ℝ) (_he : 0≤η) (hh : lam*n/2≤h) :
    4*lam*n*η^2/9≤8*h*η^2/9 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg η)]

#print axioms joint_failure_mgf
#print axioms finite_product_domination
#print axioms modal_mass
#print axioms conditioning_domination
#print axioms binomial_mode_ratio_up
#print axioms binomial_mode_ratio_down
#print axioms pilot_added_noise
#print axioms pilot_parameter_error
#print axioms pilot_q_feasible
#print axioms pilot_error_contraction
#print axioms bad_blocks_bound
#print axioms twirl_linear_seed_error
#print axioms seed_log_power
#print axioms angular_initial_weight
#print axioms angular_nonnegative
#print axioms angular_derivative_square
#print axioms correlated_order_example
#print axioms pilot_exponent_scale
end
end SharedBathCore
