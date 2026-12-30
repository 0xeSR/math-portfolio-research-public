import scripts.DefectActualMesoscopicRemovableTaylor
import scripts.DefectActualMesoscopicCompression
/-! The quadratic term is removed by a *global Lipschitz* bound BEFORE
Taylor-expanding the linear term. This costs only centred second
moments, even for an unbounded physical determinant ratio. -/
noncomputable section
open scoped ComplexConjugate Classical BigOperators
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicGlobalTaylor
open Vu.DefectActualMesoscopicRemovableTaylor Vu.DefectMesoscopicQuadraticCenter
namespace Vu.DefectActualMesoscopicQuadraticBias
theorem lift_lip(u v:ℂ)(hu:‖u‖≤1)(hv:‖v‖≤1):‖lift v-lift u‖≤3*‖v-u‖:=by
 have he:lift v-lift u=((1-v.re^2:ℝ):ℂ)*(v-u)-(((u.re+v.re)*(v.re-u.re):ℝ):ℂ)*u:=by unfold lift;push_cast;ring
 have h₀:|u.re+v.re|≤2:=(abs_add_le _ _).trans (by linarith only [(Complex.abs_re_le_norm u).trans hu,(Complex.abs_re_le_norm v).trans hv])
 have hd:|v.re-u.re|≤‖v-u‖:=by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (v-u)
 have he₀:|v.re|≤1:=(Complex.abs_re_le_norm _).trans hv
 have hb:|1-v.re^2|≤1:=by apply abs_le.mpr;constructor <;> nlinarith only [sq_nonneg v.re,mul_nonneg (sub_nonneg.mpr he₀) (add_nonneg zero_le_one (abs_nonneg v.re)),sq_abs v.re]
 rw [he];apply (norm_sub_le _ _).trans
 simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (norm_nonneg (v-u))
 have h₂:=mul_le_mul (mul_le_mul h₀ hd (abs_nonneg _) (show 0≤(2:ℝ) by norm_num)) hu (norm_nonneg _) (by positivity)
 linarith only [h₁,h₂]
theorem lip(p q:ℂ):‖g p-g q‖≤6*‖p-q‖:=by
 rw [rep,rep];have h:=lift_lip (test q) (test p) (cap q) (cap p)
 linarith only [h,lipschitz p q]
theorem split_bound(q l r:ℂ):
 ‖g (q+l+r)-g q-tangent (test q) (lin q l)‖≤6*‖r‖+30*‖l‖^2:=by
 have id:g (q+l+r)-g q-tangent (test q) (lin q l)=(g (q+l+r)-g (q+l))+(g (q+l)-g q-tangent (test q) (lin q l)):=by ring
 rw [id];apply (norm_add_le _ _).trans
 exact add_le_add (by simpa only [add_sub_cancel_left] using lip (q+l+r) (q+l)) (Vu.DefectActualMesoscopicRemovableTaylor.actual q l)
def linear(a b c x y z:ℂ):ℂ:=2*a*(x-a)-c*(y-b)-b*(z-c)
def quad(a b c x y z:ℂ):ℂ:=(x-a)^2-(y-b)*(z-c)
theorem actual_point(a b c x y z:ℂ)(M:ℝ)(_hM:0≤M)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M):
 ‖g (detₛ x y z)-g (detₛ a b c)-tangent (test (detₛ a b c)) (lin (detₛ a b c) (linear a b c x y z))‖
 ≤(6+180*M^2)*energy x y z a b c:=by
 have id:detₛ x y z=detₛ a b c+linear a b c x y z+quad a b c x y z:=by unfold detₛ linear quad;ring
 rw [id];apply (split_bound _ _ _).trans
 have hq:‖quad a b c x y z‖≤energy x y z a b c:=by
   apply (norm_sub_le _ _).trans;rw [norm_pow,norm_mul];unfold energy
   nlinarith only [sq_nonneg (‖y-b‖-‖z-c‖),sq_nonneg ‖y-b‖,sq_nonneg ‖z-c‖]
 have hL:‖linear a b c x y z‖≤M*(2*‖x-a‖+‖y-b‖+‖z-c‖):=by
   unfold linear;apply (norm_sub_le _ _).trans;apply (add_le_add_right (norm_sub_le _ _) _).trans
   simp only [norm_mul,Complex.norm_ofNat]
   have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (show 0≤(2:ℝ) by norm_num)) (norm_nonneg (x-a))
   have h2:=mul_le_mul_of_nonneg_right hc (norm_nonneg (y-b))
   have h3:=mul_le_mul_of_nonneg_right hb (norm_nonneg (z-c))
   linarith only [h1,h2,h3]
 have hCs:(2*‖x-a‖+‖y-b‖+‖z-c‖)^2≤6*energy x y z a b c:=by
   unfold energy;nlinarith only [sq_nonneg (‖x-a‖-2*‖y-b‖),sq_nonneg (‖x-a‖-2*‖z-c‖),sq_nonneg (‖y-b‖-‖z-c‖)]
 have hL₂:=pow_le_pow_left₀ (norm_nonneg _) hL 2
 nlinarith only [hq,hL₂,mul_le_mul_of_nonneg_left hCs (sq_nonneg M)]
#print axioms lift_lip
#print axioms split_bound
#print axioms actual_point
end Vu.DefectActualMesoscopicQuadraticBias
