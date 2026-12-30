import scripts.DefectActualMesoscopicAllRadiusGeometry
/-! Explicit two-sided floor control. A single logarithmic degree makes
both the geometric failure budget and the exterior attenuation power-saving. -/
noncomputable section
namespace Vu.DefectActualMesoscopicLogDegree
def degree(k x:ℝ):ℕ:=Nat.floor (Real.log x/(100*Real.log k))
theorem budget(k x:ℝ)(hk:1<k)(hx:1≤x):k^(degree k x)≤x^(1/100:ℝ):=by
 have hpos:0<k:=zero_lt_one.trans hk
 have hX:0<x:=zero_lt_one.trans_le hx
 have hlog:=Real.log_pos hk
 have hfloor:((degree k x:ℕ):ℝ)≤Real.log x/(100*Real.log k):=Nat.floor_le (div_nonneg (Real.log_nonneg hx) (by positivity))
 rw [←Real.rpow_natCast k,Real.rpow_def_of_pos hpos,Real.rpow_def_of_pos hX]
 apply Real.exp_le_exp.mpr
 have h:((degree k x:ℕ):ℝ)*(100*Real.log k)≤Real.log x:=(le_div_iff₀ (by positivity)).mp hfloor
 linarith only [h]
theorem attenuation(k ρ x:ℝ)(_hk:1<k)(hρ:0<ρ)(h₁:ρ<1)(hx:0<x):
 ρ^(degree k x)≤ρ⁻¹*x^(-(-Real.log ρ/(100*Real.log k))):=by
 have hf:Real.log x/(100*Real.log k)<(degree k x:ℝ)+1:=Nat.lt_floor_add_one _
 have hlog:=Real.log_neg hρ h₁
 have hh:=mul_le_mul_of_nonpos_left hf.le hlog.le
 rw [←Real.rpow_natCast ρ,Real.rpow_def_of_pos hρ,Real.rpow_def_of_pos hx,←Real.exp_log hρ,←Real.exp_neg,←Real.exp_add]
 apply Real.exp_le_exp.mpr
 simp only [Real.log_exp] at *
 convert sub_le_sub_right hh (Real.log ρ) using 1 <;> ring
#print axioms budget
#print axioms attenuation
end Vu.DefectActualMesoscopicLogDegree
