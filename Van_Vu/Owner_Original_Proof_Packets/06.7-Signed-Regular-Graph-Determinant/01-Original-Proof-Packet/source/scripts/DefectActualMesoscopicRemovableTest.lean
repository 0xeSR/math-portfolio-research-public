import scripts.DefectActualMesoscopicCompression
/-! A bounded inversion-odd test with removable forward and conjugate
inverse-determinant products. This version uses a symmetric real
multiplier of the stereographic test. It vanishes quadratically at
zero, while the multiplier is exactly one at both neutral branches. -/
noncomputable section
open scoped ComplexConjugate Classical BigOperators
open Vu.DefectMesoscopicInversionTest Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio
namespace Vu.DefectActualMesoscopicRemovableTest
def m (w:ℂ):ℝ:=4*Complex.normSq w/(den w)^2
def g (w:ℂ):ℂ:=(m w:ℂ)*test w
def h₁ (w:ℂ):ℂ:=4*(star w)*test w/(den w:ℂ)^2
def h₂ (w:ℂ):ℂ:=4*w*test w/(den w:ℂ)^2
theorem bounds(w:ℂ):0≤ m w ∧ m w≤1:=by
 have hs:=Complex.normSq_nonneg w;unfold m;constructor
 · positivity
 · apply (div_le_one (sq_pos_of_pos (den_pos w))).mpr;unfold den;nlinarith only [sq_nonneg (Complex.normSq w-1)]
theorem bounded(w:ℂ):‖g w‖≤1:=by
 rw [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds w).1]
 exact (mul_le_mul_of_nonneg_left (cap w) (bounds w).1).trans (by simpa using (bounds w).2)
theorem mult_inv(w:ℂ)(hw:w≠0):m w⁻¹=m w:=by
 have hs:Complex.normSq w≠0:=(Complex.normSq_pos.mpr hw).ne'
 have hd:=den_pos w;unfold den at hd;unfold m den;rw [Complex.normSq_inv]
 have hd':1+(Complex.normSq w)⁻¹=(1+Complex.normSq w)/Complex.normSq w:=by field_simp [hs];ring
 rw [hd'];field_simp [hs,hd.ne'];ring
theorem inverse(w:ℂ)(hw:w≠0):g w⁻¹= -g w:=by simp only [g,mult_inv w hw,inv w hw,mul_neg]
theorem products(w:ℂ):w*h₁ w=g w ∧ star w*h₂ w=g w:=by
 have hr:w*(star w)=(Complex.normSq w:ℂ):=Complex.mul_conj w
 unfold h₁ h₂ g m;push_cast
 constructor <;> calc
   _=4*(w*(star w))*test w/(den w:ℂ)^2:=by ring
   _= _:=by rw [hr];ring
theorem removed(w b z:ℂ)(h:w*z= -b):g w*z= -h₁ w*b ∧ g w*(star z)= -h₂ w*(star b):=by
 constructor
 · rw [←(products w).1];linear_combination h₁ w*h
 · have hh:=congrArg star h;simp only [star_mul',star_neg] at hh
   rw [←(products w).2];linear_combination h₂ w*hh
theorem physical {N d:ℕ}(q:Proposal N d→Prop)(η:ℝ)(hη:0<η)(F:Proposal N d→ℂ):
 let τ:=switchEquiv N d q;let D:=graphRatio τ graphOf η
 2*(𝔼 s:Proposal N d,F s*g (D s))=𝔼 s:Proposal N d,(F s-F (τ s))*g (D s):=by
 intro τ D;apply Vu.DefectActualMesoscopicCompression.stationary;intro s
 change g (graphRatio (switchEquiv N d q) graphOf η ((switchEquiv N d q) s))= _
 rw [graphRatio_reverse _ (restrictedFlip_involutive rawFlip (rawFlip_involutive N d) q),inverse _ (graphRatio_nonzero _ _ _ hη _)]
#print axioms bounded
#print axioms inverse
#print axioms products
#print axioms removed
#print axioms physical
end Vu.DefectActualMesoscopicRemovableTest
