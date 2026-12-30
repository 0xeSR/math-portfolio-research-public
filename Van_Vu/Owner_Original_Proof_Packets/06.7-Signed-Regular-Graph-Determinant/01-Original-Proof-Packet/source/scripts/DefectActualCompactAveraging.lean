import scripts.DefectActualCompactImaginaryRelease
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualClippedChartGuards
namespace Vu.DefectActualCompactAveraging
variable {S:Type*}[Fintype S][Nonempty S]
theorem weighted(P:S→Prop)(F W V:S→ℂ)(e:S→ℝ)(z:ℂ)(a b c k:ℝ)(hF:∀s,‖F s‖≤1)(ha:0≤a)(hb:0≤b)
 (_he:∀s,0≤e s)(hW:∀s,P s→‖V s-z*W s‖≤a+b*e s)(hv:‖masked P (fun s=>F s*V s)‖≤k)
 (hm:(𝔼 s:S,if P s then e s else 0)≤c):
 ‖z‖*‖masked P (fun s=>F s*W s)‖≤k+a+b*c:=by
 let Z:=masked P (fun s=>F s*W s)
 let Y:=masked P (fun s=>F s*V s)
 have eqn:Y-z*Z=𝔼 s:S,(if P s then F s*(V s-z*W s) else 0):=by
   unfold Y Z masked;rw [Finset.mul_expect,←Finset.expect_sub_distrib]
   apply Finset.expect_congr rfl;intro s _
   by_cases h:P s <;> (simp [h];try ring)
 have hp(s:S):‖(if P s then F s*(V s-z*W s) else 0)‖≤a+b*(if P s then e s else 0):=by
   by_cases h:P s
   · simp only [if_pos h,norm_mul];exact (mul_le_mul (hF s) (hW s h) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
   · simp [h,ha]
 have hv':‖Y-z*Z‖≤a+b*c:=by
   rw [eqn];apply (RCLike.norm_expect_le (K:=ℝ)).trans
   have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hp s)
   simp only [Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const] at hw
   exact hw.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm hb) a)
 rw [←norm_mul];change ‖z*Z‖≤_
 have h:=norm_sub_le Y (Y-z*Z);rw [sub_sub_cancel] at h
 exact h.trans (by linarith only [hv,hv'])
#print axioms weighted
end Vu.DefectActualCompactAveraging
