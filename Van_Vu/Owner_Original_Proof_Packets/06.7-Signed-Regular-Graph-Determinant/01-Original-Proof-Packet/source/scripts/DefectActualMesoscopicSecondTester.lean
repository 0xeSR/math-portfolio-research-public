import scripts.DefectActualMesoscopicTrueResponse
import scripts.DefectActualMesoscopicCenterBudget
/-! The true variance-driving second tester. Its leading conditional
mean includes a factor |G(q)|, and its sole residual is the actual
inverse-free marked slope covariance (plus rank-two Taylor error). -/
noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualMesoscopicScalarResponse
open Vu.DefectActualMesoscopicCenterBudget Vu.DefectActualMesoscopicRemovableGradient
namespace Vu.DefectActualMesoscopicSecondTester
theorem coeff(q k:ℂ):‖P q k‖≤36*‖k‖ ∧‖Q q k‖≤36*‖k‖:=by
 have h1:=dgcap q k;have h2:=dgcap q (k*Complex.I);rw [norm_mul,Complex.norm_I,mul_one] at h2
 constructor
 · unfold P;rw [norm_div,Complex.norm_ofNat]
   have h:=norm_sub_le (V q k 1) (Complex.I*V q k Complex.I)
   simp only [V,mul_one,norm_star,norm_mul,Complex.norm_I,one_mul] at h
   unfold V;simp only [mul_one];linarith only [h,h1,h2]
 · unfold Q;rw [norm_div,Complex.norm_ofNat]
   have h:=norm_add_le (V q k 1) (Complex.I*V q k Complex.I)
   simp only [V,mul_one,norm_star,norm_mul,Complex.norm_I,one_mul] at h
   unfold V;simp only [mul_one];linarith only [h,h1,h2]
variable {S:Type*}[Fintype S][Nonempty S]
theorem actual(q k H:ℂ)(D B R:S→ℂ)(e b t:ℝ)(ht:0<t)
 (hR:∀s,‖R s-(P q k*(Complex.I/(t:ℂ))*(h₁ (D s)*B s)+Q q k*(star (Complex.I/(t:ℂ)))*(h₂ (D s)*star (B s)))‖≤e)
 (h1:‖(𝔼 s:S,h₁ (D s)*B s)-h₁ q*H‖≤b)(h2:‖(𝔼 s:S,h₂ (D s)*star (B s))-h₂ q*star H‖≤b):
 ‖(𝔼 s:S,R s)‖≤e+(100*‖k‖*‖g q‖*‖H‖+72*‖k‖*b)/t:=by
 let U:=𝔼 s:S,h₁ (D s)*B s;let W:=𝔼 s:S,h₂ (D s)*star (B s)
 let i:=Complex.I/(t:ℂ)
 have irr:‖i‖=1/t:=by unfold i;rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
 have hr:‖(𝔼 s:S,R s)-(P q k*i*U+Q q k*star i*W)‖≤e:=by
   rw [show (𝔼 s:S,R s)-(P q k*i*U+Q q k*star i*W)=𝔼 s:S,(R s-(P q k*i*(h₁ (D s)*B s)+Q q k*star i*(h₂ (D s)*star (B s)))) by simp only [Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,U,W]]
   exact (RCLike.norm_expect_le (K:=ℝ)).trans ((Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hR s)).trans_eq (Fintype.expect_const e))
 have hu:‖U‖≤b+‖h₁ q‖*‖H‖:=by calc
   _=‖(U-h₁ q*H)+h₁ q*H‖:=by rw [sub_add_cancel]
   _≤_:= (norm_add_le _ _).trans (by rw [norm_mul];exact add_le_add_right h1 _)
 have hw:‖W‖≤b+‖h₂ q‖*‖H‖:=by calc
   _=‖(W-h₂ q*star H)+h₂ q*star H‖:=by rw [sub_add_cancel]
   _≤_:= (norm_add_le _ _).trans (by rw [norm_mul,norm_star];exact add_le_add_right h2 _)
 have hc:=coeff q k;have hcharged:=charged q k
 have hb:0≤b:=(norm_nonneg _).trans h1
 have h₁:‖P q k‖*‖U‖≤36*‖k‖*b+50*‖k‖*‖g q‖*‖H‖:=by
   nlinarith only [mul_le_mul_of_nonneg_left hu (norm_nonneg (P q k)),mul_le_mul_of_nonneg_right hc.1 hb,mul_le_mul_of_nonneg_right hcharged.1 (norm_nonneg H)]
 have h₂:‖Q q k‖*‖W‖≤36*‖k‖*b+50*‖k‖*‖g q‖*‖H‖:=by
   nlinarith only [mul_le_mul_of_nonneg_left hw (norm_nonneg (Q q k)),mul_le_mul_of_nonneg_right hc.2 hb,mul_le_mul_of_nonneg_right hcharged.2 (norm_nonneg H)]
 have hs:‖P q k*i*U+Q q k*star i*W‖≤(100*‖k‖*‖g q‖*‖H‖+72*‖k‖*b)/t:=by
   apply (norm_add_le _ _).trans;simp only [norm_mul,norm_star,irr]
   rw [show ‖P q k‖*(1/t)*‖U‖+‖Q q k‖*(1/t)*‖W‖=(‖P q k‖*‖U‖+‖Q q k‖*‖W‖)/t by ring]
   apply div_le_div_of_nonneg_right _ ht.le;linarith only [h₁,h₂]
 calc
   _=‖((𝔼 s:S,R s)-(P q k*i*U+Q q k*star i*W))+(P q k*i*U+Q q k*star i*W)‖:=by rw [sub_add_cancel]
   _≤_:= (norm_add_le _ _).trans (add_le_add hr hs)
#print axioms coeff
#print axioms actual
end Vu.DefectActualMesoscopicSecondTester
