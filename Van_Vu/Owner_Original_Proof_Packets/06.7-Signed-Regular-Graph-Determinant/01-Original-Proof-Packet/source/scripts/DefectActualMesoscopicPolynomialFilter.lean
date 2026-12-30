import scripts.DefectActualMesoscopicCompression
/-! A single explicitly geometric polynomial and residual for each
spectral parameter, at every degree including growing M. No
degree-dependent appeal to compactness or qualitative approximation. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Vu.DefectActualMesoscopicPolynomialFilter
def base (l x:ℂ):ℂ:=1-x^2/l^2
def ratio (l z x:ℂ):ℂ:=base l x/base l z
def polynomialPart (M:ℕ)(l z x:ℂ):ℂ:=(x+z)/(l^2*base l z)*(∑j∈Finset.range M,ratio l z x^j)
def residual (M:ℕ)(l z x:ℂ):ℂ:=(ratio l z x)^M/(x-z)
theorem telescope (M:ℕ)(l z x:ℂ)(hl:l≠0)(hz:base l z≠0):
 (x-z)*polynomialPart M l z x=1-(ratio l z x)^M:=by
 have h:(x-z)*((x+z)/(l^2*base l z))=1-ratio l z x:=by
   unfold ratio;field_simp [hl,hz];unfold base;field_simp [hl];ring_nf;simp
 unfold polynomialPart;rw [←mul_assoc,h]
 linear_combination -(geom_sum_mul (ratio l z x) M)
theorem split (M:ℕ)(l z x:ℂ)(hl:l≠0)(hz:base l z≠0)(hx:x≠z):
 (x-z)⁻¹=polynomialPart M l z x+residual M l z x:=by
 apply mul_left_cancel₀ (sub_ne_zero.mpr hx);rw [mul_inv_cancel₀ (sub_ne_zero.mpr hx),mul_add,telescope M l z x hl hz]
 unfold residual;field_simp [sub_ne_zero.mpr hx]
theorem pure (l x η:ℝ)(_hl:0<l):
 ratio l ((η:ℂ)*Complex.I) x=(((1-x^2/l^2)/(1+η^2/l^2):ℝ):ℂ):=by
 unfold ratio base;push_cast;rw [mul_pow,Complex.I_sq];ring
theorem point (M:ℕ)(l x η ρ:ℝ)(hl:0<l)(hx:|x|≤l)(hρ:0≤ρ)(hr:1-x^2/l^2≤ρ):
 ‖residual M l ((η:ℂ)*Complex.I) x‖≤ρ^M/‖(x:ℂ)-(η:ℂ)*Complex.I‖:=by
 have hx':x^2≤l^2:=by rw [←sq_abs x];exact pow_le_pow_left₀ (abs_nonneg _) hx 2
 have hn:0≤1-x^2/l^2:=sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hl)).mpr hx')
 have hdn:0≤η^2/l^2:=div_nonneg (sq_nonneg _) (sq_nonneg _)
 have hp:0<1+η^2/l^2:=by linarith
 have hle:(1-x^2/l^2)/(1+η^2/l^2)≤ρ:=by
   apply (div_le_iff₀ hp).mpr;nlinarith only [hr,mul_nonneg hρ hdn]
 unfold residual;rw [norm_div,norm_pow,pure l x η hl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn hp.le)]
 exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hn hp.le) hle M) (norm_nonneg _)
#print axioms telescope
#print axioms split
#print axioms pure
#print axioms point
end Vu.DefectActualMesoscopicPolynomialFilter
