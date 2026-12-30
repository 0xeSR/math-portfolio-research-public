import scripts.DefectActualMesoscopicRemovableTest
/-! The removable test detects the actual branch D≈1 without a
hypothesis about the inverse determinant. Its nonholomorphic
multiplier differs from one by an exact square of the sphere coordinate. -/
noncomputable section
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualMesoscopicTestBranch
theorem one_minus (w:ℂ):1-m w=(test w).re^2:=by
 change 1-4*Complex.normSq w/(den w)^2=((Complex.normSq w-1)/den w)^2
 field_simp [(den_pos w).ne'];unfold den;ring
theorem zero_at_one:test 1=0:=by simpa using (exact_linear (1:ℂ))
theorem first_error(w:ℂ):‖g w-(w-1)‖≤(9/2:ℝ)*‖w-1‖^2:=by
 have hcap:=cap w;have hl:‖test w‖≤2*‖w-1‖:=by simpa only [zero_at_one,sub_zero] using lipschitz w 1
 have hre:|(test w).re|≤‖test w‖:=Complex.abs_re_le_norm _
 have hm:=one_minus w
 have hsq:(test w).re^2≤(2*‖w-1‖)^2:=by
   rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hre.trans hl) 2
 have hh:‖g w-test w‖≤(2*‖w-1‖)^2:=by
   have he:g w-test w=((m w-1:ℝ):ℂ)*test w:=by unfold g;push_cast;ring
   rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (bounds w).2)]
   have hnon:0≤1-m w:=sub_nonneg.mpr (bounds w).2
   calc
     _=(1-m w)*‖test w‖:=by ring
     _≤(1-m w)*1:=mul_le_mul_of_nonneg_left hcap hnon
     _≤_:=by rw [mul_one,hm];exact hsq
 have ht:‖g w-(w-1)‖≤‖g w-test w‖+‖test w-(w-1)‖:=by simpa only [dist_eq_norm] using dist_triangle (g w) (test w) (w-1)
 have hr:=remainder w
 nlinarith only [hh,hr,ht]
theorem local_inverse(w:ℂ)(hw:‖w-1‖≤1/9):‖w-1‖≤2*‖g w‖:=by
 have he:=first_error w
 have hle:‖w-1‖≤‖g w‖+‖g w-(w-1)‖:=by calc
   _=‖g w-(g w-(w-1))‖:=by congr 1;abel
   _≤_:=norm_sub_le _ _
 nlinarith only [he,hle,mul_nonneg (norm_nonneg (w-1)) (sub_nonneg.mpr hw)]
#print axioms one_minus
#print axioms first_error
#print axioms local_inverse
end Vu.DefectActualMesoscopicTestBranch
