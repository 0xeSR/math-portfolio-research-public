import scripts.DefectActualMesoscopicGrowingBudget
import LocalLaw.ParameterGrowth
noncomputable section
open Filter LocalLaw
open scoped Topology
open Vu.DefectActualMesoscopicLogDegree Vu.DefectActualMesoscopicGrowingBudget
namespace Vu.DefectActualMesoscopicPowerBudget
theorem small_degree(k:ℝ)(hk:1<k):
 ∀ᶠ n:ℕ in atTop,(degree k (n:ℝ):ℝ)^2≤(n:ℝ)^(1/8:ℝ):=by
 let c:ℝ:=(100*Real.log k)⁻¹
 have hc:0<c:=inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos hk))
 filter_upwards [eventually_const_mul_log_rpow_le (c^2) 2 (1/8) (by norm_num),eventually_ge_atTop 1] with n h hn
 have hℓ:0≤Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn)
 have hf:(degree k (n:ℝ):ℝ)≤c*Real.log (n:ℝ):=by
   unfold degree;rw [div_eq_inv_mul];exact Nat.floor_le (mul_nonneg hc.le hℓ)
 have h1:=pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
 rw [mul_pow] at h1;exact h1.trans (by convert h using 1;norm_num)
theorem geom(x k:ℝ)(hx:1≤x)(hk:0≤k)(m r:ℝ)(_hm:0 ≤ m)(hr:0≤r)(hM:m^2≤x^(1/8:ℝ))(hR:r≤k^24*x^(2/25:ℝ)):
 32*m^2*(2*x^(1/2:ℝ)/x+4*r/x)≤(64+128*k^24)*x^(-(1/4:ℝ)):=by
 have hx':0<x:=zero_lt_one.trans_le hx
 have ht:0≤2*x^(1/2:ℝ)/x+4*r/x:=by positivity
 have hr':2*x^(1/2:ℝ)/x+4*r/x≤2*x^(1/2:ℝ)/x+4*(k^24*x^(2/25:ℝ))/x:=by gcongr
 have h₁:x^(1/8:ℝ)*x^(1/2:ℝ)/x≤x^(-(1/4:ℝ)):=by
   rw [div_eq_mul_inv,←Real.rpow_neg_one x,←Real.rpow_add hx',←Real.rpow_add hx'];apply Real.rpow_le_rpow_of_exponent_le hx;norm_num
 have h₂:x^(1/8:ℝ)*x^(2/25:ℝ)/x≤x^(-(1/4:ℝ)):=by
   rw [div_eq_mul_inv,←Real.rpow_neg_one x,←Real.rpow_add hx',←Real.rpow_add hx'];apply Real.rpow_le_rpow_of_exponent_le hx;norm_num
 apply (mul_le_mul (mul_le_mul_of_nonneg_left hM (show 0≤(32:ℝ) by norm_num)) hr' ht (by positivity)).trans
 calc
  _=64*(x^(1/8:ℝ)*x^(1/2:ℝ)/x)+128*k^24*(x^(1/8:ℝ)*x^(2/25:ℝ)/x):=by ring
  _≤_:=by nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (pow_nonneg hk 24)]
theorem event(x k:ℝ)(hx:0<x)(R:ℝ)(hR:R≤4*k^60*x^(1/5:ℝ)):R*x^(-(1/2:ℝ))≤4*k^60*x^(-(3/10:ℝ)):=by
 apply (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hx.le _)).trans_eq
 rw [mul_assoc,←Real.rpow_add hx];norm_num
theorem atten(x ρ a k:ℝ)(hk:1<k)(hr:0<ρ)(hρ:ρ<1)(hx:0<x)(ha:0<a):
 let γ:ℝ:= -Real.log ρ/(100*Real.log k)
 (2*(ρ^(degree k x)/a))^2≤(2*(ρ⁻¹/a))^2*x^(-(2*γ)):=by
 intro γ;have h:=attenuation k ρ x hk hr hρ hx
 have h1:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h ha.le) (show 0≤(2:ℝ) by norm_num)
 apply (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
 change (2*(ρ⁻¹*x^(-γ)/a))^2=_
 rw [show 2*(ρ⁻¹*x^(-γ)/a)=2*(ρ⁻¹/a)*x^(-γ) by ring,mul_pow,←Real.rpow_mul_natCast hx.le]
 congr 2;norm_num;ring
#print axioms small_degree
#print axioms geom
#print axioms event
#print axioms atten
end Vu.DefectActualMesoscopicPowerBudget
