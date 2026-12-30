import scripts.DefectActualTraceRootCoercivity
/-! Replace the literal instantaneous Im m_d singular numerator by the
exact transport constant kappa0. The mismatch divided by eta stays
bounded on the whole positive axis, so costs O(H), not log N. -/
noncomputable section
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectTransportCoefficient
 Vu.DefectKestenMcKayCavityGlue Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceRootCoercivity
namespace Vu.DefectActualInstantaneousVariance
theorem scalar (u v:ℝ) (hu:0≤u) (hv:0≤v):
  |u/(1+u^2)-v/(1+v^2)|≤|u-v|:=by
  have hpos:0<(1+u^2)*(1+v^2):=by positivity
  have h:(u/(1+u^2)-v/(1+v^2))=(u-v)*(1-u*v)/((1+u^2)*(1+v^2)):=by
    field_simp [show (1+u^2:ℝ)≠0 by positivity,show (1+v^2:ℝ)≠0 by positivity];ring
  rw [h,abs_div,abs_mul,abs_of_pos hpos,div_le_iff₀ hpos]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply abs_le.mpr;constructor
  · nlinarith only [sq_nonneg (u-v),sq_nonneg (u*v),mul_nonneg hu hv]
  · nlinarith only [sq_nonneg u,sq_nonneg v,sq_nonneg (u*v),mul_nonneg hu hv]
theorem cavity_rate (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):|cavityU d η-cavityU d 0|≤η:=by
  let u:=cavityU d η;let v:=cavityU d 0;let q:ℝ:=(d:ℝ)-1
  have hd':(3:ℝ)≤d:=by exact_mod_cast hd
  have hq:1≤q:=by unfold q;linarith
  have hq₀:0<q:=zero_lt_one.trans_le hq
  have hu:0<u:=cavityU_pos d η hd hη.le;have hv:0<v:=cavityU_pos d 0 hd le_rfl
  have hv₀:q*v^2=1:=by
    unfold v;rw [cavityU_zero d hd,div_pow,one_pow,Real.sq_sqrt hq₀.le];change q*(1/q)=1;field_simp
  have hU:η*u+q*u^2=1:=cavity_quadratic d η hd hη
  have hd₀:0<q*(v+u):=by positivity
  have he:v-u=η*u/(q*(v+u)):=by apply (eq_div_iff hd₀.ne').mpr;nlinarith only [hv₀,hU]
  have hcap:u≤q*(v+u):=by nlinarith only [mul_le_mul_of_nonneg_right hq hu.le,mul_nonneg hq₀.le hv.le]
  change |u-v|≤η;rw [abs_sub_comm,he,abs_of_nonneg (by positivity),div_le_iff₀ hd₀]
  exact mul_le_mul_of_nonneg_left hcap hη.le
theorem actual (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):
   |8*(center d η).im-kappa0 d|/η≤8:=by
  let u:=cavityU d η;let v:=cavityU d 0
  have hU:(center d η).im=u/(1+u^2):=by rw [imaginary_center d η hd hη];simp only [Complex.mul_I_im,Complex.ofReal_re];rfl
  have hV:kappa0 d=8*(v/(1+v^2)):=by rw [←kappa_at_zero d hd];simp [kappa,v]
  rw [hU,hV,←mul_sub,abs_mul,abs_of_pos (by norm_num:0<(8:ℝ)),div_le_iff₀ hη]
  exact mul_le_mul_of_nonneg_left ((scalar u v (cavityU_pos d η hd hη.le).le (cavityU_pos d 0 hd le_rfl).le).trans (cavity_rate d η hd hη)) (by norm_num)
#print axioms scalar
#print axioms cavity_rate
#print axioms actual
end Vu.DefectActualInstantaneousVariance
