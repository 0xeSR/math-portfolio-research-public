import scripts.DefectActualTraceRootCoercivity
import scripts.DefectActualMesoscopicCompression
/-! Finite positive-axis bounds for the centered switch polynomial.
All constants finite; its sensitivity on the bounded source disk is
uniform in N and in 0<eta<=d. -/
noncomputable section
open scoped Classical
open Vu.DefectActualWeightedCross Vu.DefectActualMesoscopicCompression Vu.DefectMesoscopicQuadraticCenter
 Vu.DefectActualTraceRootCoercivity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualOldMarkedCavity Vu.DefectActualMeanBondInverse
namespace Vu.DefectActualTraceLipschitz
def edge (d:ℕ) (η:ℝ) (w:ℂ):ℂ:=(1+((η:ℂ)*Complex.I)*w)/(d:ℂ)
theorem Rcap (N d:ℕ) (η:ℝ) (hN:0<N) (hd:0<d):‖R0 (N:=N) (d:=d) η‖≤1/(N:ℝ):=by
  have hh:(d:ℝ)≤‖(d:ℂ)-(η:ℂ)*Complex.I‖:=by simpa using Complex.re_le_norm ((d:ℂ)-(η:ℂ)*Complex.I)
  have h1:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d by omega)
  have hn:(0:ℝ)<N:=by exact_mod_cast hN
  rw [R0,norm_div,norm_one,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_left zero_le_one hn
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1.trans hh) hn.le
theorem edge_bound (d:ℕ) (η:ℝ) (w:ℂ) (hd:0<d) (hη:0<η) (hηd:η≤d):
    ‖edge d η w‖≤1+‖w‖:=by
  have h1:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d by omega)
  rw [edge,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(d:ℝ))).mpr
  apply (norm_add_le ..).trans;simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_I,mul_one]
  linarith only [mul_le_mul_of_nonneg_right hηd (norm_nonneg w),h1, mul_comm (d:ℝ) ‖w‖]
theorem vertex_bound (N d:ℕ) (η B:ℝ) (w:ℂ) (hd:0<d) (hη:0<η) (hηd:η≤d)
    (hr:‖R0 (N:=N) (d:=d) η‖≤1) (hw:‖w‖≤B):
    ‖A N d η w‖≤5+2*B ∧ ‖J N d η w‖≤2*(B+1):=by
  have hp:=edge_bound d η w hd hη hηd
  change ‖1-2*edge d η w+2*R0 (N:=N) (d:=d) η‖≤_ ∧ _
  constructor
  · apply (norm_add_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans
    simp only [norm_one,norm_mul,Complex.norm_ofNat];linarith
  · rw [J,norm_mul,Complex.norm_ofNat];exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hw hr)) (by norm_num)
theorem exact_change (N d:ℕ) (η:ℝ) (x y:ℂ):
    D N d η x-D N d η y=(x-y)*(
      (-2)*(((η:ℂ)*Complex.I)/(d:ℂ))*(A N d η x+A N d η y)-2*(J N d η x+J N d η y)):=by
  unfold D detₛ A J;ring
theorem actual (N d:ℕ) (η B:ℝ) (x y:ℂ) (hd:0<d) (hη:0<η) (hηd:η≤d)
    (hr:‖R0 (N:=N) (d:=d) η‖≤1) (hx:‖x‖≤B) (hy:‖y‖≤B):
    ‖D N d η x-D N d η y‖≤(28+16*B)*‖x-y‖:=by
  have h₁:=vertex_bound N d η B x hd hη hηd hr hx
  have h₂:=vertex_bound N d η B y hd hη hηd hr hy
  have hz:‖((η:ℂ)*Complex.I)/(d:ℂ)‖≤1:=by
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
    exact (div_le_one (by positivity)).mpr hηd
  have hw:‖(-2:ℂ)*(((η:ℂ)*Complex.I)/(d:ℂ))‖≤2:=by
    rw [norm_mul,norm_neg,Complex.norm_ofNat];linarith
  rw [exact_change,norm_mul,mul_comm (28+16*B)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans;rw [norm_mul ((-2:ℂ)*_) _,norm_mul (2:ℂ) _,Complex.norm_ofNat]
  have ha:‖A N d η x+A N d η y‖≤(5+2*B)+(5+2*B):=(norm_add_le ..).trans (add_le_add h₁.1 h₂.1)
  have hb:‖J N d η x+J N d η y‖≤2*(B+1)+2*(B+1):=(norm_add_le ..).trans (add_le_add h₁.2 h₂.2)
  linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg (A N d η x+A N d η y)),ha,hb]
theorem neutral_error (N d:ℕ) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
    ‖D N d η (center d η)-1‖≤20/(N:ℝ):=by
  let m:=center d η;let h:=g d η
  have hm:‖m‖≤1:=center_norm d η hd hη
  have hh:‖h‖≤1:=cavity_norm d η hd hη
  have hp:‖edge d η m‖≤1:=by rw [edge,←tree_edge d η hη hd,norm_mul,norm_neg];exact (mul_le_mul hm hh (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change ‖physicalD N d η m-1‖≤_
  rw [corrected,neutral d η hd hη]
  have hb:‖1-2*edge d η m+2*m‖≤5:=by
    apply (norm_add_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans;simp only [norm_one,norm_mul,Complex.norm_ofNat];linarith
  rw [add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (norm_nonneg _))).trans
  have hR:=Rcap N d η hN (by omega)
  calc
    _=20*‖R0 (N:=N) (d:=d) η‖:=by ring
    _≤20*(1/(N:ℝ)):=mul_le_mul_of_nonneg_left hR (by norm_num)
    _=_:=by ring
#print axioms Rcap
#print axioms edge_bound
#print axioms actual
#print axioms neutral_error
end Vu.DefectActualTraceLipschitz
