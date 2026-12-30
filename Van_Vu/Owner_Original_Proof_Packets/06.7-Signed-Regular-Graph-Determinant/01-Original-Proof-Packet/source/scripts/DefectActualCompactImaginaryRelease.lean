import scripts.DefectActualMesoscopicConditionalBias
import scripts.DefectActualGeometryMass
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualClippedChartGuards Vu.DefectActualConditionedPhysicalMoment Vu.DefectGeometryConditionedBand
namespace Vu.DefectActualCompactImaginaryRelease
variable {S:Type*}[Fintype S]
theorem point(w:ℂ):((w.im:ℝ):ℂ)=(w-star w)/(2*Complex.I):=by
 apply (eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).mpr
 apply Complex.ext <;> (simp [Complex.mul_im,Complex.mul_re,Complex.star_def];try ring)
theorem weighted(P:S→Prop)(F W:S→ℂ)(v:ℝ)
 (hp:‖masked P (fun s=>F s*W s)‖≤v)(hn:‖masked P (fun s=>star (F s)*W s)‖≤v):
 ‖masked P (fun s=>F s*((W s).im:ℂ))‖≤v:=by
 let z:=fun s=>if P s then F s*W s else 0
 let t:=fun s=>if P s then star (F s)*W s else 0
 have he:masked P (fun s=>F s*((W s).im:ℂ))=((𝔼 s:S,z s)-star (𝔼 s:S,t s))/(2*Complex.I):=by
   rw [←Vu.DefectActualMesoscopicConditionalBias.star_avg,←Finset.expect_sub_distrib,Finset.expect_div]
   unfold masked;apply Finset.expect_congr rfl;intro s _
   by_cases h:P s
   · simp only [z,t,if_pos h,point,star_mul',star_star];ring
   · simp [z,t,h]
 rw [he,norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
 apply (div_le_iff₀ (by norm_num)).mpr
 have h:=norm_sub_le (𝔼 s:S,z s) (star (𝔼 s:S,t s));rw [norm_star] at h
 change ‖𝔼 s:S,z s‖≤v at hp
 change ‖𝔼 s:S,t s‖≤v at hn
 linarith only [hp,hn,h]
theorem conditioned(P:S→Prop)(f:S→ℂ)(v:ℝ)(hp:1/2≤‖fraction P‖)(h:‖masked P f‖≤v):
 ‖goodExpect P f‖≤2*v:=by
 rw [normalized,norm_mul] at h
 have h':=mul_le_mul_of_nonneg_right hp (norm_nonneg (goodExpect P f))
 linarith only [h,h']
#print axioms weighted
#print axioms conditioned
end Vu.DefectActualCompactImaginaryRelease
