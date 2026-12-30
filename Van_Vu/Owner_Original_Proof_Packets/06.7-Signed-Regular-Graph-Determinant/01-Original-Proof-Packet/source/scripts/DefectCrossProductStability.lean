import scripts.DefectActualCrossRows
/-! A single transverse quadratic energy controls both starred and
unstarred products under the linearized two-edge jet. In particular
no square root of a rejection mass need be paid. -/
noncomputable section
namespace Vu.DefectCrossProductStability
def op (b:Bool) (z:ℂ):ℂ:=if b then star z else z
theorem op_norm (b:Bool) (z:ℂ):‖op b z‖=‖z‖:=by cases b <;> simp [op]
theorem op_sub (b:Bool) (a z:ℂ):op b (a-z)=op b a-op b z:=by cases b <;> simp [op]
theorem sqrt_cost (x:ℂ) (C E S:ℝ) (hC:0≤C) (hE:0≤E) (hS:0≤S)
    (hx:‖x‖^2≤C*E^2*S):‖x‖≤Real.sqrt C*E*Real.sqrt S:=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hx using 1
  rw [mul_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hS]
theorem point (b:Bool) (x y r s:ℂ) (K E S:ℝ) (hK:0≤K) (hE:0≤E) (hE₁:E≤1) (hS:0≤S)
    (hx:‖x-r‖^2≤K*E^2*S) (hy:‖y-s‖^2≤K*E^2*S)
    (hr:‖r‖^2≤4*S) (hs:‖s‖^2≤4*S):
    ‖x*op b y-r*op b s‖≤Real.sqrt K*(4+Real.sqrt K)*E*S:=by
  let k:=Real.sqrt K;let t:=Real.sqrt S
  have ht:0≤t:=Real.sqrt_nonneg S
  have hk:0≤k:=Real.sqrt_nonneg K
  have h₁:=sqrt_cost (x-r) K E S hK hE hS hx
  have h₂:=sqrt_cost (y-s) K E S hK hE hS hy
  have hsmall(z:ℂ)(hh:‖z‖^2≤4*S):‖z‖≤2*t:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖z‖^2≤(2*Real.sqrt S)^2
    rw [mul_pow,Real.sq_sqrt hS];norm_num;exact hh
  have h₃:=hsmall r hr;have h₄:=hsmall s hs
  change ‖x-r‖≤k*E*t at h₁
  change ‖y-s‖≤k*E*t at h₂
  have hcap:‖y‖≤(2+k)*t:=by
    have hh:=norm_add_le (y-s) s
    rw [sub_add_cancel] at hh
    have hke:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁ hk) ht
    simp only [mul_one] at hke
    linarith only [hh,h₂,h₄,hke]
  rw [show x*op b y-r*op b s=(x-r)*op b y+r*op b (y-s) by rw [op_sub];ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,op_norm]
  have hw:=add_le_add (mul_le_mul h₁ hcap (norm_nonneg _) (by positivity)) (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))
  apply hw.trans_eq
  change k*E*t*((2+k)*t)+2*t*(k*E*t)=k*(4+k)*E*S
  rw [←Real.sq_sqrt hS];change k*E*t*((2+k)*t)+2*t*(k*E*t)=k*(4+k)*E*t^2
  ring
#print axioms point
end Vu.DefectCrossProductStability
