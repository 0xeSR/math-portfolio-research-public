import scripts.DefectActualMesoscopicRatioSlope
/-! Explicit sixth-order cost suffices in the height-uniform graph cap.
All Bernoulli rejection costs and squared Young costs are included. -/
noncomputable section
namespace Vu.DefectActualMesoscopicPolynomialCost
open Vu.DefectActualMesoscopicRatioSlope Vu.DefectActualMesoscopicMaskedMixed
theorem actual {m K t v b p a:ℝ}(hm:1≤ m)(hK:1≤K)(ht:0<t)(hv:0≤v)(hb:0≤b)(hp:0≤p)(_ha:0≤a)
 (hvt:v≤K*m/t)(hbt:b≤K*m/t)(hpt:p≤K*m/t):
 2*p+(6+180*m^2)*48*v≤10000*K*m^3/t ∧
 (48+1920*m^2)*(4/t)^2+(3200*m^3*a+576*m*(4*cost₁ m (48*v) (16*b) p))/t≤
 (3200*m^3)*a/t+(80000000*K*m^6)/t^2 ∧
 80000000*K*m^6+(2*(10000*K*m^3)+3200*m^3)^2/4≤300000000*K^2*m^6:=by
 have hm₀:0≤ m:=zero_le_one.trans hm;have hk₀:0≤K:=zero_le_one.trans hK
 have hmt(i j:ℕ)(hij:i≤j):m^i≤ m^j:=pow_le_pow_right₀ hm hij
 have hkm:0≤K*m/t:=by positivity
 have hm2:1≤ m^2:=one_le_pow₀ hm
 have hm4:1≤ m^4:=one_le_pow₀ hm
 have hm6:1≤ m^6:=one_le_pow₀ hm
 have hco:cost m≤250*m^2:=by
   unfold cost;nlinarith only [hm2,hmt 1 2 (by decide),sq_nonneg m]
 have hcv:0≤cost m:=by unfold cost;positivity
 have hx:6+180*m^2≤186*m^2:=by linarith only [hm2]
 have hy:(10+276*m^2)*m^2≤286*m^4:=by nlinarith only [hmt 2 4 (by decide)]
 have hsum:48*v+16*b+p≤65*(K*m/t):=by linarith only [hvt,hbt,hpt]
 have hcost:4*cost₁ m (48*v) (16*b) p≤130000*K*m^5/t:=by
   unfold cost₁
   have h₁:=mul_le_mul hy (mul_le_mul_of_nonneg_left hvt (show 0≤(48:ℝ) by norm_num)) (by positivity) (by positivity)
   have h₂:=mul_le_mul hco hsum (by positivity) (by positivity)
   have he: m^2*(K*m/t)≤ m^4*(K*m/t):=mul_le_mul_of_nonneg_right (hmt 2 4 (by decide)) hkm
   have hnn:=mul_nonneg (zero_le_one.trans hm4) hkm
   simp only [div_eq_mul_inv,inv_pow] at h₁ h₂ he hnn ⊢
   nlinarith only [h₁,h₂,he,hnn]
 have hkm':0≤K/t:=by positivity
 constructor
 · have h₁:=mul_le_mul (mul_le_mul_of_nonneg_right hx (show 0≤(48:ℝ) by norm_num)) hvt hv (by positivity)
   have h₂:=mul_le_mul_of_nonneg_right (hmt 1 3 (by decide)) hkm'
   have hnn:=mul_nonneg (pow_nonneg hm₀ 3) hkm'
   simp only [div_eq_mul_inv,inv_pow,pow_one] at h₁ hpt h₂ hnn ⊢
   nlinarith only [h₁,hpt,h₂,hnn]
 constructor
 · have hcc:=mul_le_mul_of_nonneg_left hcost (show 0≤576*m by positivity)
   have hκ:1≤K*m^6:=one_le_mul_of_one_le_of_one_le hK hm6
   have hκ':m^2≤K*m^6:=(hmt 2 6 (by decide)).trans (le_mul_of_one_le_left (pow_nonneg hm₀ 6) hK)
   have h₁:48+1920*m^2≤1968*(K*m^6):=by linarith only [hκ,hκ']
   have h₂:=mul_le_mul_of_nonneg_right h₁ (sq_nonneg (4/t))
   have h₃:=div_le_div_of_nonneg_right hcc ht.le
   have hnn:=mul_nonneg (mul_nonneg hk₀ (pow_nonneg hm₀ 6)) (sq_nonneg t⁻¹)
   simp only [div_eq_mul_inv,←inv_pow] at h₂ h₃ hnn ⊢
   simp only [mul_pow,←inv_pow] at h₂ h₃ hnn ⊢
   nlinarith only [h₂,h₃,hnn]
 · have hkm3:=le_mul_of_one_le_left (pow_nonneg hm₀ 3) hK
   have h₁:2*(10000*K*m^3)+3200*m^3≤23200*K*m^3:=by nlinarith only [hkm3]
   have h₂:=pow_le_pow_left₀ (by positivity) h₁ 2
   have h₃:=mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide:2≠0)) (pow_nonneg hm₀ 6)
   nlinarith only [h₂,h₃,mul_nonneg (sq_nonneg K) (pow_nonneg hm₀ 6)]
#print axioms actual
end Vu.DefectActualMesoscopicPolynomialCost
