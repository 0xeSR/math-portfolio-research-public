import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LedgerCircuit
noncomputable def profile (z:ℝ):ℝ:=5*(1+z)/(9+z)

theorem profile_monotone (x y:ℝ) (hx:0≤x) (hxy:x≤y):profile x≤profile y:=by
  have hy:0≤y:=hx.trans hxy
  unfold profile
  apply (div_le_div_iff₀ (by linarith :0<9+x) (by linarith :0<9+y)).mpr
  nlinarith

theorem profile_one : profile 1=1:=by norm_num [profile]

theorem profile_deviation_identity (u v:ℝ) (hu:0≤u) (hv:0≤v):
    profile ((1+u)*(1+v))-1 =
      4*(u+v+u*v)/(10+u+v+u*v):=by
  unfold profile
  have huv:=mul_nonneg hu hv
  have hden:0<10+u+v+u*v:=by linarith
  have he:9+(1+u)*(1+v)=10+u+v+u*v:=by ring
  rw [he]
  field_simp [ne_of_gt hden]
  ring

-- Exact inequality used to sharpen the profile tail in the V8 patch.
theorem profile_clean_deviation_bound (u v:ℝ) (hu:0≤u) (hv:0≤v)
    (hU:u≤3/250) (hV:v≤3/250):
    profile ((1+u)*(1+v))-1≤(503/1250)*(u+v):=by
  rw [profile_deviation_identity u v hu hv]
  have huv:=mul_nonneg hu hv
  have hden:0<10+u+v+u*v:=by linarith
  have hsmall: u*v≤(3/500)*(u+v):=by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hV),mul_nonneg hv (sub_nonneg.mpr hU)]
  apply (div_le_iff₀ hden).mpr
  have hs:0≤u+v:=by linarith
  have hb:0≤u+v+u*v:=by linarith
  nlinarith [mul_nonneg hs hb]

theorem profile_supersolution_factor : (503/1250:ℝ)*(1+25/17)<1:=by norm_num
theorem parity_tangent_integer : (5:ℕ)^51<3^75:=by decide
theorem p_cutoff_integer : (277:ℕ)*2^21<10^9:=by decide
theorem profile_C0_integer : 8*(5905:ℕ)^2<3*93000000:=by decide
theorem dirty_cell_count : 2*(248:ℕ)*(248-1)=122512:=by decide
theorem dirty_cell_numerator : (3000000:ℕ)+122512*277=36935824:=by decide
theorem beta_exact_rational :
    (36935824/10^9:ℚ)^2+1/2^23<1/27^2:=by norm_num
theorem gamma_integer_bound : 27^2<(2:ℕ)^(50+93):=by decide
theorem bundle_threshold : (248:ℕ)-50-2*93+1=13:=by decide
theorem explicit_mask_union_inequality :
    4*(2:ℚ)^248*(277/10^9)^13<1/2^23:=by norm_num

#print axioms profile_monotone
#print axioms profile_one
#print axioms profile_deviation_identity
#print axioms profile_clean_deviation_bound
#print axioms profile_supersolution_factor
#print axioms parity_tangent_integer
#print axioms p_cutoff_integer
#print axioms profile_C0_integer
#print axioms dirty_cell_count
#print axioms dirty_cell_numerator
#print axioms beta_exact_rational
#print axioms gamma_integer_bound
#print axioms bundle_threshold
#print axioms explicit_mask_union_inequality
end LedgerCircuit
