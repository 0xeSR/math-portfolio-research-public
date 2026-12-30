import scripts.DefectSignedCMSMarkedSeries
import GeneralizedBulk.Gaussian.WeightedResponse
/-! Actual anchored Sine-one subgaussian estimate makes the weights of finite
complex resolvent sources integrable to every positive power, even with a
bounded graph-dependent phase. -/
noncomputable section
open MeasureTheory BourgadeHuang BourgadeHuang.RationalBulk GeneralizedBulk GeneralizedBulk.Analysis
open scoped BigOperators Topology Classical
namespace Vu.DefectSignedSourceMoments
variable {S:Type*}[MeasurableSpace S]{n:ℕ}
def expSum (s:AnchoredCountingState)(v r:Fin n→ℂ):ℂ:=Complex.exp (∑i,r i*anchoredNevanlinna s (v i))
theorem moments (P:Measure S)[IsProbabilityMeasure P](X:S→AnchoredCountingState)(mX:Measurable X)(hL:P.map X=Vu.DefectSignedCMSMarkedSeries.law)
 (B:S→ℂ)(mB:Measurable B)(hB:∀ᵐ x ∂P,‖B x‖≤1)(v r:Fin n→ℂ)(hv:∀i,(v i).im≠0):
 AllMoments P (fun x=>B x*expSum (X x) v r):=by
 let C:=∑i,‖r i‖*(1+‖v i‖+‖1+(v i)^2‖/|(v i).im|)
 have hC:0≤C:=by positivity
 let sum:=fun x=>∑i,r i*anchoredNevanlinna (X x) (v i)
 have hx:Measurable sum:=Finset.measurable_sum _ (fun i _=>((continuous_anchoredNevanlinna (hv i)).measurable.comp mX).const_mul _)
 have mE:Measurable (fun x=>expSum (X x) v r):=Complex.continuous_exp.measurable.comp hx
 have hsum(x):‖sum x‖≤C*‖(X x).val.2‖:=by
   apply (norm_sum_le _ _).trans;rw [Finset.sum_mul];apply Finset.sum_le_sum;intro i _
   rw [norm_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (norm_anchoredNevanlinna_le_anchor (X x) (hv i)) (norm_nonneg _)
 refine ⟨(mB.mul mE).aestronglyMeasurable,fun k=>?_⟩
 obtain ⟨t,ht,he⟩:=sineBetaAnchoredLaw_exponentialSquare (1:ℚ) (by norm_num)
 have hi:Integrable (fun s:AnchoredCountingState=>Real.exp (((k:ℝ)*C)*‖s.val.2‖)) Vu.DefectSignedCMSMarkedSeries.law:=by
   simpa using integrable_anchor_polynomial_exp _ ht he (by norm_num:(0:ℝ)≤1) 0 ((k:ℝ)*C)
 rw [←hL] at hi
 apply (hi.comp_measurable mX).mono' ((mB.mul mE).norm.pow_const k).aestronglyMeasurable
 filter_upwards [hB] with x hbx
 rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
 calc
   ‖B x*expSum (X x) v r‖^k≤(Real.exp (C*‖(X x).val.2‖))^k:=by
     apply pow_le_pow_left₀ (norm_nonneg _);rw [norm_mul]
     apply le_trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _));rw [one_mul]
     exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hsum x))
   _=Real.exp (((k:ℝ)*C)*‖(X x).val.2‖):=by rw [←Real.exp_nat_mul,mul_assoc]
#print axioms moments
end Vu.DefectSignedSourceMoments
