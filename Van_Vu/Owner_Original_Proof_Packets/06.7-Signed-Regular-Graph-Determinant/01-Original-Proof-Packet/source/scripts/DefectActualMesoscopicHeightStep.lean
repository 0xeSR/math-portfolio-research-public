import scripts.DefectActualTracePositiveHeightContinuity
import scripts.DefectActualSpectralLog
/-! A geometric height step, for the actual unscaled adjacency trace.
If only the upper endpoint lies in a bounded spectral branch, no
uniform bound or good event at the lower endpoint is needed. -/
noncomputable section

open scoped BigOperators Classical
open Vu.DefectActualSpectralLog Vu.DefectActualEdgeResolventMoments Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualMesoscopicHeightStep
def v (x a:ℝ):ℂ:=(x:ℂ)-(a:ℂ)*Complex.I
theorem sqv(x a:ℝ):‖v x a‖^2=x^2+a^2:=by
 rw [Complex.sq_norm];simp [v,Complex.normSq_apply,pow_two]
theorem iminv(x a:ℝ):(v x a)⁻¹.im=a/‖v x a‖^2:=by
 rw [Complex.inv_im,←Complex.sq_norm];simp [v]
theorem kernel (x a b:ℝ)(ha:0<a)(hab:a≤b):‖(v x a)⁻¹-(v x b)⁻¹‖≤((b-a)/a)*(v x b)⁻¹.im:=by
 have hb:=ha.trans_le hab
 have haz:v x a≠0:=shifted_eigenvalue_nonzero x a ha
 have hbz:v x b≠0:=shifted_eigenvalue_nonzero x b hb
 have A:0<‖v x a‖:=norm_pos_iff.mpr haz
 have B:0<‖v x b‖:=norm_pos_iff.mpr hbz
 have hcmp:a*‖v x b‖≤b*‖v x a‖:=by
   apply (sq_le_sq₀ (mul_nonneg ha.le B.le) (mul_nonneg hb.le A.le)).mp
   rw [mul_pow,mul_pow,sqv,sqv]
   nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab 2))]
 have he:(v x a)⁻¹-(v x b)⁻¹=(((a-b:ℝ):ℂ)*Complex.I)/(v x a*v x b):=by
   field_simp [haz,hbz];unfold v;push_cast;ring
 rw [he,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hab),iminv]
 rw [div_le_iff₀ (mul_pos A B)]
 have hratio:1≤b*‖v x a‖/(a*‖v x b‖):=(le_div_iff₀ (mul_pos ha B)).mpr (by simpa only [one_mul] using hcmp)
 calc
   _=(b-a)*1:=by ring
   _≤(b-a)*(b*‖v x a‖/(a*‖v x b‖)):=mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hab)
   _=_:=by field_simp [ha.ne',B.ne'];ring
theorem actual {N d:ℕ}(G:RegularGraph N d)(a b:ℝ)(ha:0<a)(hab:a≤b):
 ‖signal G a-signal G b‖≤((b-a)/a)*(signal G b).im:=by
 let A:=G.val.adjMatrix ℂ;let hr:=shifted_adjacency_hermitian G
 have sig(t:ℝ)(ht:0<t):signal G t=𝔼 i:Fin N,(v (hr.eigenvalues i) t)⁻¹:=by
   rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin];exact congrArg (fun z:ℂ=>z/(N:ℂ)) (shifted_inverse_spectral_trace A hr t ht)
 rw [sig a ha,sig b (ha.trans_le hab),←Finset.expect_sub_distrib]
 apply (RCLike.norm_expect_le (K:=ℝ)).trans
 calc
   _≤𝔼 i:Fin N,((b-a)/a)*(v (hr.eigenvalues i) b)⁻¹.im:=Finset.expect_le_expect (fun i _=>kernel _ a b ha hab)
   _=_:=by rw [←Finset.mul_expect,Complex.im_expect]
#print axioms kernel
#print axioms actual
end Vu.DefectActualMesoscopicHeightStep
