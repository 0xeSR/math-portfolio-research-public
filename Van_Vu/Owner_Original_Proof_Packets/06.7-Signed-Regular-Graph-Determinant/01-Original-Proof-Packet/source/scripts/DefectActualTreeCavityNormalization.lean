import scripts.DefectActualMarkedTreeReference
import scripts.DefectKestenMcKayCavityGlue
/-! Source local-law diagonal and normalized semicircle edge correspond
to the literal unscaled imaginary cavity and root transforms used in the
star and ordinary switch modules. -/
noncomputable section
open LocalLaw
open scoped Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualTreeCavityNormalization
def param (d : ℕ) (η : ℝ):ℂ:=(η:ℂ)*Complex.I/(factor d:ℂ)
def center (d : ℕ) (η : ℝ):ℂ:=((-(η:ℂ)*Complex.I)-(d:ℂ)*g d η)⁻¹
theorem factor_pos (d : ℕ) (hd : 3≤d) : 0<factor d:=by
  have hh : (3:ℝ)≤d:=by exact_mod_cast hd
  exact Real.sqrt_pos.mpr (by linarith)
theorem factor_square (d : ℕ) (hd : 3≤d) : (factor d:ℂ)^2=(d:ℂ)-1:=by
  have hh : (3:ℝ)≤d:=by exact_mod_cast hd
  exact_mod_cast (show factor d^2=(d:ℝ)-1 from Real.sq_sqrt (by linarith))
theorem normalized_semicircle (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):
    semicircleRoot (param d η)=(factor d:ℂ)*g d η:=by
  have hf:=factor_pos d hd
  have hf' : (factor d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hf.ne'
  have hg:=g_ne_zero d η hd hη
  have he:=spectral_point d η hd hη
  push_cast at he
  have hx := congrArg (·*g d η) he
  change (- (g d η)⁻¹-((d:ℂ)-1)*g d η)*g d η=((η:ℂ)*Complex.I)*g d η at hx
  rw [sub_mul,neg_mul,inv_mul_cancel₀ hg] at hx
  symm;apply semicircleRoot_unique
  · simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη hf
  · rw [mul_pow,factor_square d hd]
    unfold param
    field_simp [hf']
    linear_combination -(factor d:ℂ)*hx
  · have hh:=cavity_small d η hd hη
    rw [show Complex.I*(Real.sqrt ((d:ℝ)-1):ℂ)*g d η=Complex.I*((factor d:ℂ)*g d η) by rw [mul_assoc];rfl,
      norm_mul,Complex.norm_I,one_mul] at hh
    exact hh.le
theorem normalized_edge (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):
    Vu.DefectActualMarkedTreeReference.h d (param d η)=g d η:=by
  have hf' : (factor d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (factor_pos d hd).ne'
  unfold Vu.DefectActualMarkedTreeReference.h
  rw [normalized_semicircle d η hd hη]
  change (factor d:ℂ)*g d η*(↑((factor d)⁻¹):ℂ)=_
  rw [Complex.ofReal_inv];field_simp
theorem normalized_center (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):
    Vu.DefectActualMarkedTreeReference.m d (param d η)=(factor d:ℂ)*center d η:=by
  have hf' : (factor d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (factor_pos d hd).ne'
  have hq : (((d-1:ℕ):ℂ))=(d:ℂ)-1:=by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  have hq' : (((d-1:ℕ):ℂ))≠0:=Nat.cast_ne_zero.mpr (by omega)
  have heq : -(param d η)-((d:ℂ)/((d-1:ℕ):ℂ))*((factor d:ℂ)*g d η)=
      ((-(η:ℂ)*Complex.I)-(d:ℂ)*g d η)/(factor d:ℂ):=by
    unfold param
    field_simp [hf',hq']
    have hd0 : (d:ℂ)-1≠0:=hq ▸ hq'
    field_simp [hd0]
    linear_combination (d:ℂ)*g d η*(factor_square d hd)
  unfold Vu.DefectActualMarkedTreeReference.m kestenMcKayTransform center
  rw [normalized_semicircle d η hd hη,heq,inv_div,div_eq_mul_inv]
#print axioms normalized_semicircle
#print axioms normalized_edge
#print axioms normalized_center
end Vu.DefectActualTreeCavityNormalization
