import scripts.DefectMesoscopicGlobalTaylor
/-! Second-order global remainder for the *removable* reversal test.
No fourth moment assumption and no excluded determinant values. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicGlobalTaylor
namespace Vu.DefectActualMesoscopicRemovableTaylor
def lift(z:ℂ):ℂ:=((1-z.re^2:ℝ):ℂ)*z
def tangent(z t:ℂ):ℂ:=((1-z.re^2:ℝ):ℂ)*t-((2*z.re*t.re:ℝ):ℂ)*z
theorem rep(w:ℂ):g w=lift (test w):=by
 unfold g lift;congr 2;linarith only [Vu.DefectActualMesoscopicTestBranch.one_minus w]
theorem tangent_sub(z u v:ℂ):tangent z u-tangent z v=tangent z (u-v):=by unfold tangent;push_cast;simp only [Complex.sub_re];push_cast;ring
theorem tangent_cap(z t:ℂ)(hz:‖z‖≤1):‖tangent z t‖≤3*‖t‖:=by
 have ha:= (Complex.abs_re_le_norm z).trans hz
 have hs:0≤1-z.re^2:=by rw [←sq_abs];nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (add_nonneg zero_le_one (abs_nonneg z.re))]
 have hb:|1-z.re^2|≤1:=by rw [abs_of_nonneg hs];linarith only [sq_nonneg z.re]
 apply (norm_sub_le _ _).trans
 simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
 have h₁:=mul_le_mul_of_nonneg_right hb (norm_nonneg t)
 have h₂:=mul_le_mul (show 2*|z.re|≤2 by linarith) (Complex.abs_re_le_norm t) (abs_nonneg _) (show 0≤(2:ℝ) by norm_num)
 have h₃:=mul_le_mul h₂ hz (norm_nonneg z) (by positivity)
 linarith only [h₁,h₃]
theorem lift_exact(u v:ℂ):lift v-lift u-tangent u (v-u)=
 -(((u.re+v.re)*(v.re-u.re):ℝ):ℂ)*(v-u)-(((v.re-u.re)^2:ℝ):ℂ)*u:=by
 unfold lift tangent;simp only [Complex.sub_re];push_cast;ring
theorem lift_err(u v:ℂ)(hu:‖u‖≤1)(hv:‖v‖≤1):‖lift v-lift u-tangent u (v-u)‖≤3*‖v-u‖^2:=by
 rw [lift_exact]
 apply (norm_sub_le _ _).trans
 simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
 have h₀:|u.re+v.re|≤2:=(abs_add_le _ _).trans (by linarith only [(Complex.abs_re_le_norm u).trans hu,(Complex.abs_re_le_norm v).trans hv])
 have hd:|v.re-u.re|≤‖v-u‖:=by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (v-u)
 have h₁:=mul_le_mul_of_nonneg_right (mul_le_mul h₀ hd (abs_nonneg _) (show 0≤(2:ℝ) by norm_num)) (norm_nonneg (v-u))
 have h₂:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) hu (norm_nonneg _) (sq_nonneg _)
 nlinarith only [h₁,h₂]
theorem actual(q x:ℂ):‖g (q+x)-g q-tangent (test q) (lin q x)‖≤30*‖x‖^2:=by
 let z:=test q;let y:=test (q+x);let D:=y-z
 have he:lift y-lift z-tangent z (lin q x)=(lift y-lift z-tangent z D)+tangent z (D-lin q x):=by rw [←tangent_sub z D (lin q x)];ring
 rw [rep,rep];change ‖lift y-lift z-tangent z (lin q x)‖≤_;rw [he];apply (norm_add_le _ _).trans
 have hd:‖D‖≤2*‖x‖:=by simpa only [D,y,z,add_sub_cancel_left] using lipschitz (q+x) q
 have hx:=pow_le_pow_left₀ (norm_nonneg _) hd 2
 have h₁:=lift_err z y (cap q) (cap (q+x));change _≤3*‖D‖^2 at h₁
 have h₂:=tangent_cap z (D-lin q x) (cap q)
 have h₃:=bound q x;change ‖D-lin q x‖≤_ at h₃
 nlinarith only [h₁,h₂,h₃,hx]
#print axioms rep
#print axioms lift_err
#print axioms actual
end Vu.DefectActualMesoscopicRemovableTaylor
