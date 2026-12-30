import scripts.DefectActualMesoscopicPolynomialSlope
import scripts.DefectActualMesoscopicFilteredVariance
/-! The whole differentiated resolvent coefficient splits exactly
into two local real-polynomial pieces and the derivative of the
filtered residual. This identity holds on the physical height axis. -/
noncomputable section
open Polynomial GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.External.RegularSpectralData
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicPolynomialFilter Vu.DefectActualMesoscopicLocalPolynomial
open Vu.DefectActualMesoscopicFilteredExpansion Vu.DefectActualMesoscopicFilterSlope
open Vu.DefectActualMesoscopicPolynomialSlope
namespace Vu.DefectActualMesoscopicHeightMultiplier
def P₁(M:ℕ)(l η:ℝ):Polynomial ℝ:=C η*X*W₁ M l η
def P₂(M:ℕ)(l η:ℝ):Polynomial ℝ:=C η*(W M l η+C η*W₁ M l η)
def full(x η:ℝ):ℂ:=(η:ℂ)*Complex.I/(f x η)^2
def tail(M:ℕ)(l x η:ℝ):ℂ:=(η:ℂ)*(Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 η) x*v M l x η)
theorem poly(M:ℕ)(l x η:ℝ):
 HasDerivAt (fun t:ℝ=>((x:ℂ)+(t:ℂ)*Complex.I)*(((W M l t).eval x:ℝ):ℂ))
 (Complex.I*(((W M l η).eval x:ℝ):ℂ)+((x:ℂ)+(η:ℂ)*Complex.I)*(((W₁ M l η).eval x:ℝ):ℂ)) η:=by
 have hw:=Vu.DefectActualMesoscopicPolynomialSlope.actual M l x η
 have hz:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 η:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=η))
 simpa only [one_mul,Function.comp_apply] using (((hz.mul_const Complex.I).const_add (x:ℂ)).mul hw.ofReal_comp)
theorem actual(M:ℕ)(l x η:ℝ)(hl:0<l)(hη:0<η):
 full x η=(((P₁ M l η).eval x:ℝ):ℂ)+Complex.I*(((P₂ M l η).eval x:ℝ):ℂ)+tail M l x η:=by
 have hn(t:ℝ)(ht:0<t):f x t≠0:=by intro e;have h:=congrArg Complex.im e;simp [f] at h;linarith
 have he: (fun t:ℝ=>1/f x t)=ᶠ[nhds η] fun t=>((x:ℂ)+(t:ℂ)*Complex.I)*(((W M l t).eval x:ℝ):ℂ)+Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 t) x:=by
   filter_upwards [lt_mem_nhds hη] with t ht
   have hne:(x:ℂ)≠spectralParameter 0 t:=by intro e;have hh:=congrArg Complex.im e;simp [spectralParameter] at hh;linarith
   have hb:base l (spectralParameter 0 t)≠0:=by rw [base_pure];exact Complex.ofReal_ne_zero.mpr (bpos l t).ne'
   have h:=split M l (spectralParameter 0 t) x (Complex.ofReal_ne_zero.mpr hl.ne') hb hne
   rw [eval_split M l t x hl] at h
   have eq:=h
   simp only [Q₁,Q₂,eval_mul,eval_C,eval_X,Complex.ofReal_mul,spectralParameter,Complex.ofReal_zero,zero_add] at eq
   simp only [one_div,f,spectralParameter,Complex.ofReal_zero,zero_add];linear_combination eq
 have hf:=Vu.DefectActualMesoscopicRatioDerivative.factor x η;change HasDerivAt (f x) (-Complex.I) η at hf
 have hp:HasDerivAt (fun t:ℝ=>1/f x t) (Complex.I/(f x η)^2) η:=by convert (hasDerivAt_const η (1:ℂ)).div hf (hn η hη) using 1;ring
 have hs:=(poly M l x η).add (Vu.DefectActualMesoscopicFilterSlope.actual M l x η hl hη)
 have h:=hp.unique (hs.congr_of_eventuallyEq he)
 unfold full tail P₁ P₂;simp only [eval_mul,eval_C,eval_X,eval_add,Complex.ofReal_add,Complex.ofReal_mul]
 linear_combination (η:ℂ)*h
theorem tail_bound(M:ℕ)(l x η:ℝ)(hl:1≤l)(hη:0<η)(hM:(M:ℝ)*η^2≤1):
 ‖tail M l x η‖≤3*‖Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 η) x‖:=by
 unfold tail;rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
 have h:=Vu.DefectActualMesoscopicFilterSlope.scaled M l x η hl hη hM
 nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 η) x))]
#print axioms actual
#print axioms tail_bound
end Vu.DefectActualMesoscopicHeightMultiplier
