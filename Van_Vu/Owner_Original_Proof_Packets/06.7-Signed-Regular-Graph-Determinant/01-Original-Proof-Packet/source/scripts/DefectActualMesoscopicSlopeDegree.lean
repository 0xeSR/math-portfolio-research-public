import scripts.DefectActualMesoscopicSlopeBounds
import scripts.DefectActualMesoscopicPowerBudget
noncomputable section
open Filter LocalLaw
open scoped Topology
open Vu.DefectActualMesoscopicLogDegree Vu.DefectActualMesoscopicSlopeBounds
namespace Vu.DefectActualMesoscopicSlopeDegree
theorem native(k l:ℝ)(hk:1<k):
 ∀ᶠ n:ℕ in atTop,(B (degree k (n:ℝ)) l)^2≤(n:ℝ)^(1/8:ℝ):=by
 let c:ℝ:=(100*Real.log k)⁻¹
 have hc:0<c:=inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos hk))
 let C:ℝ:=(2*l+3)^2*(c+1)^4
 filter_upwards [eventually_const_mul_log_rpow_le C 4 (1/8) (by norm_num),eventually_log_ge_nat 1] with n h hn
 have hf:(degree k (n:ℝ):ℝ)≤c*Real.log (n:ℝ):=by
   unfold degree;rw [div_eq_inv_mul];exact Nat.floor_le (mul_nonneg hc.le (zero_le_one.trans hn))
 have hm:(degree k (n:ℝ):ℝ)+1≤(c+1)*Real.log (n:ℝ):=by linarith only [hf,hn]
 have h4:=pow_le_pow_left₀ (show 0≤(degree k (n:ℝ):ℝ)+1 by positivity) hm 4
 rw [mul_pow] at h4
 apply le_trans _ (show C*Real.log (n:ℝ)^4≤_ by rw [←Real.rpow_natCast];exact h)
 unfold B C;nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (2*l+3))]
#print axioms native
end Vu.DefectActualMesoscopicSlopeDegree
