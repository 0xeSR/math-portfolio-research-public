import scripts.DefectActualMesoscopicQuotientFactors
/-! Uniform second-order Taylor estimates for BOTH actual inverse
factors. No algebraic denominator or inverse random determinant
survives in the theorem's hypotheses. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectMesoscopicGlobalTaylor Vu.DefectActualMesoscopicQuotientFactors
namespace Vu.DefectActualMesoscopicQuotientTaylor
structure jet(f:ℂ→ℂ)(L:ℂ→ℂ→ℂ)(b k e:ℝ):Prop where
 cap:∀q,‖f q‖≤b
 lip:∀q p,‖f q-f p‖≤k*‖q-p‖
 rem:∀q x,‖f (q+x)-f q-L q x‖≤e*‖x‖^2
def prodL(f g:ℂ→ℂ)(L M:ℂ→ℂ→ℂ)(q x:ℂ):ℂ:=L q x*g q+f q*M q x
theorem prod {f g:ℂ→ℂ}{L M:ℂ→ℂ→ℂ}{b c k j e r:ℝ}(F:jet f L b k e)(G:jet g M c j r):
 jet (fun q=>f q*g q) (prodL f g L M) (b*c) (k*c+b*j) (e*c+b*r+k*j):=by
 have hb:0≤b:=(norm_nonneg _).trans (F.cap 0);have hc:0≤c:=(norm_nonneg _).trans (G.cap 0)
 have hk:0≤k:=by have h:=F.lip 1 0;simp only [sub_zero,norm_one,mul_one] at h;exact (norm_nonneg _).trans h
 have he:0≤e:=by have h:=F.rem 0 1;simp only [norm_one,one_pow,mul_one] at h;exact (norm_nonneg _).trans h
 constructor
 · intro q;rw [norm_mul];exact mul_le_mul (F.cap q) (G.cap q) (norm_nonneg _) hb
 · intro q p;rw [show f q*g q-f p*g p=(f q-f p)*g q+f p*(g q-g p) by ring]
   apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul]
   have h₁:=mul_le_mul (F.lip q p) (G.cap q) (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))
   have h₂:=mul_le_mul (F.cap p) (G.lip q p) (norm_nonneg _) hb
   nlinarith only [h₁,h₂]
 · intro q x
   rw [show f (q+x)*g (q+x)-f q*g q-prodL f g L M q x=
     (f (q+x)-f q-L q x)*g q+f q*(g (q+x)-g q-M q x)+(f (q+x)-f q)*(g (q+x)-g q) by unfold prodL;ring]
   apply (norm_add_le _ _).trans;apply (add_le_add_right (norm_add_le _ _) _).trans
   simp only [norm_mul]
   have h₁:=mul_le_mul (F.rem q x) (G.cap q) (norm_nonneg _) (mul_nonneg he (sq_nonneg _))
   have h₂:=mul_le_mul (F.cap q) (G.rem q x) (norm_nonneg _) hb
   have h₃:=mul_le_mul (F.lip (q+x) q) (G.lip (q+x) q) (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))
   rw [add_sub_cancel_left] at h₃;nlinarith only [h₁,h₂,h₃]
theorem cj {f:ℂ→ℂ}{L:ℂ→ℂ→ℂ}{b k e:ℝ}(F:jet f L b k e):
 jet (fun q=>star (f q)) (fun q x=>star (L q x)) b k e:=by
 constructor
 · intro q;rw [norm_star];exact F.cap q
 · intro q p;rw [←star_sub,norm_star];exact F.lip q p
 · intro q x;rw [←star_sub,←star_sub,norm_star];exact F.rem q x
theorem Sjet:jet (fun q=>(S₀ q:ℂ)) (fun q x=>-((lin q x).re:ℂ)) 2 2 6:=by
 constructor
 · intro q;rw [Complex.norm_real,Real.norm_eq_abs]
   have h:=Complex.abs_re_le_norm (test q);have hc:=Vu.DefectMesoscopicInversionTest.cap q
   unfold S₀;exact (abs_sub _ _).trans (by rw [abs_one];linarith)
 · intro q p
   have he:(S₀ q:ℂ)-(S₀ p:ℂ)= -(((test q-test p).re:ℝ):ℂ):=by unfold S₀;simp only [Complex.sub_re];push_cast;ring
   rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lipschitz q p)
 · intro q x
   have he:(S₀ (q+x):ℂ)-(S₀ q:ℂ)- -((lin q x).re:ℂ)= -(((test (q+x)-test q-lin q x).re:ℝ):ℂ):=by unfold S₀;simp only [Complex.sub_re];push_cast;ring
   rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (Vu.DefectMesoscopicGlobalTaylor.bound q x)
theorem actual:∃L M:ℂ→ℂ→ℂ,jet h₁ L 2 10 46 ∧jet h₂ M 2 10 46:=by
 have F:jet T₀ L₀ 1 2 6:=⟨Vu.DefectActualMesoscopicQuotientFactors.cap,Vu.DefectActualMesoscopicQuotientFactors.lip,Vu.DefectActualMesoscopicQuotientFactors.bound⟩
 have H:jet test lin 1 2 6:=⟨Vu.DefectMesoscopicInversionTest.cap,lipschitz,Vu.DefectMesoscopicGlobalTaylor.bound⟩
 have a₁:=prod (prod (cj F) Sjet) H
 have a₂:=prod (prod F Sjet) H
 norm_num at a₁ a₂
 rw [show h₁=fun q=>star (T₀ q)*(S₀ q:ℂ)*test q from funext (fun q=>(Vu.DefectActualMesoscopicQuotientFactors.actual q).1),
    show h₂=fun q=>T₀ q*(S₀ q:ℂ)*test q from funext (fun q=>(Vu.DefectActualMesoscopicQuotientFactors.actual q).2)]
 exact ⟨_,_,a₁,a₂⟩
#print axioms actual
end Vu.DefectActualMesoscopicQuotientTaylor
