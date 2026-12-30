import scripts.DefectActualMesoscopicTestBranch
noncomputable section
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualCompactLogResponse
theorem actual(w:ℂ)(hw:w≠0):|Real.log ‖w‖| *‖g w‖≤8*‖w-1‖^2:=by
 let r:=‖w‖;let e:=‖w-1‖
 have hr:0<r:=norm_pos_iff.mpr hw
 have h1:|r-1|≤e:=by simpa only [norm_one] using (abs_norm_sub_norm_le w (1:ℂ))
 have hl:‖test w‖≤2*e:=by simpa only [Vu.DefectActualMesoscopicTestBranch.zero_at_one,sub_zero] using Vu.DefectMesoscopicInversionTest.lipschitz w 1
 have hm:‖g w‖=m w*‖test w‖:=by rw [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds w).1]
 rw [hm];change |Real.log r| *(m w*‖test w‖)≤8*e^2
 by_cases hx:1≤r
 · rw [abs_of_nonneg (Real.log_nonneg hx)]
   have hle:Real.log r≤e:=(Real.log_le_sub_one_of_pos hr).trans ((le_abs_self _).trans h1)
   have hgm:m w*‖test w‖≤2*e:=(mul_le_mul (bounds w).2 hl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
   exact (mul_le_mul hle hgm (mul_nonneg (bounds w).1 (norm_nonneg _)) (norm_nonneg _)).trans (by nlinarith only [sq_nonneg e])
 · have hsmall:r≤1:=(lt_of_not_ge hx).le
   have hlog:|Real.log r| *r≤e:=by
     rw [abs_of_nonpos (Real.log_nonpos hr.le hsmall)]
     have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
     rw [Real.log_inv] at h
     have h':=(mul_le_mul_of_nonneg_right h hr.le)
     rw [sub_mul,inv_mul_cancel₀ hr.ne',one_mul] at h'
     exact h'.trans (by rw [abs_of_nonpos (sub_nonpos.mpr hsmall)] at h1;linarith only [h1])
   have hden:1≤den w:=by unfold den;linarith only [Complex.normSq_nonneg w]
   have hden₂:1≤(den w)^2:=one_le_pow₀ hden
   have hmw:m w≤4*r^2:=by
     unfold m;rw [←Complex.sq_norm];apply div_le_self (by positivity) hden₂
   have hr2:r^2≤r:=by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hsmall)]
   have hg:m w*‖test w‖≤(4*r)*(2*e):=mul_le_mul (hmw.trans (by linarith only [hr2])) hl (norm_nonneg _) (by positivity)
   calc _≤|Real.log r| *((4*r)*(2*e)):=mul_le_mul_of_nonneg_left hg (abs_nonneg _)
        _=(|Real.log r| *r)*(8*e):=by ring
        _≤e*(8*e):=mul_le_mul_of_nonneg_right hlog (by dsimp[e];positivity)
        _=_:=by ring
#print axioms actual
end Vu.DefectActualCompactLogResponse
