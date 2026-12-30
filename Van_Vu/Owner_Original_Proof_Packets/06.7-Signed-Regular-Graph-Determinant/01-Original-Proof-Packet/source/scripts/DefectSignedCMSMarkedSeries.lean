import BourgadeHuang.RationalBulk.ChargedDerivatives
import BourgadeHuang.RationalBulk.GaussianBetaLimit
/-! Common complex power series after multiplying by an arbitrary measurable
bounded mark on a joint extension of the actual Sine-one base. Derivatives
include the mark, with no independence hypothesis. -/
noncomputable section
open scoped Topology BigOperators NNReal ENNReal
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace Vu.DefectSignedCMSMarkedSeries
set_option maxHeartbeats 1500000
abbrev law:Measure AnchoredCountingState:=sineBetaAnchoredLaw (1:ℚ) (by norm_num)
variable {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℂ E]
variable (P:Measure Ω)(X:Ω→AnchoredCountingState)(hX:Measurable X)(hL:P.map X=law)
 (B:Ω→ℂ)(hB:Measurable B)(h1:∀ω,‖B ω‖≤1)
include hX hL hB h1
theorem weighted {f:AnchoredCountingState→E→ℂ}{x:E}(hf:HasAnchoredPowerSeries f x):
 ∃(r:ℝ≥0)(q:Ω→FormalMultilinearSeries ℂ E ℂ),0 < r ∧
  (∀n,Integrable (fun ω=>q ω n) P) ∧
  (∀ω,HasFPowerSeriesOnBall (fun z=>B ω*f (X ω) z) (q ω) x r) ∧
  HasFPowerSeriesOnBall (fun z=>∫ω,B ω*f (X ω) z ∂P) (integralFormalMultilinearSeries (μ:=P) q) x r:=by
 obtain ⟨r,hr,p,L,_,hpm,hp,hpb⟩:=hf
 obtain ⟨a,ha,he⟩:=sineBetaAnchoredLaw_exponentialSquare (1:ℚ) (by norm_num)
 have hi:Integrable (fun s:AnchoredCountingState=>Real.exp (L*‖s.val.2‖)) law:=by
   simpa using integrable_anchor_polynomial_exp law ha he (by norm_num:(0:ℝ)≤1) 0 L
 have hi':Integrable (fun ω=>Real.exp (L*‖(X ω).val.2‖)) P:=by
   rw [←hL] at hi;exact hi.comp_measurable hX
 let q : Ω → FormalMultilinearSeries ℂ E ℂ := fun ω => B ω • p (X ω)
 have hm(n):StronglyMeasurable (fun ω=>q ω n):=hB.stronglyMeasurable.smul ((hpm n).comp_measurable hX)
 have hq(ω:Ω)(n:ℕ):‖q ω n‖≤Real.exp (L*‖(X ω).val.2‖)/(r:ℝ)^n:=by
   change ‖B ω • p (X ω) n‖≤_
   exact (ContinuousMultilinearMap.opNorm_smul_le (B ω) (p (X ω) n)).trans ((mul_le_of_le_one_left (norm_nonneg (p (X ω) n)) (h1 ω)).trans (hpb (X ω) n))
 have hqi(n):Integrable (fun ω=>q ω n) P:=(hi'.div_const _).mono' (hm n).aestronglyMeasurable (Eventually.of_forall (fun ω=>hq ω n))
 have hs(ω):HasFPowerSeriesOnBall (fun z=>B ω*f (X ω) z) (q ω) x r:=(hp (X ω)).const_smul
 exact ⟨r,q,hr,hqi,hs,hasFPowerSeriesOnBall_integral _ q x r hr hs hqi _ hi' (fun _=>Real.exp_nonneg _) hq⟩
theorem analytic {f:AnchoredCountingState→E→ℂ}{x:E}(hf:HasAnchoredPowerSeries f x):
 AnalyticAt ℂ (fun z=>∫ω,B ω*f (X ω) z ∂P) x:=by
 obtain ⟨r,q,hr,hqi,hs,h⟩:=weighted P X hX hL B hB h1 hf
 exact h.analyticAt
theorem derivN {f:AnchoredCountingState→ℂ→ℂ}{x:ℂ}(hf:HasAnchoredPowerSeries f x)(n:ℕ):
 Integrable (fun ω=>B ω*iteratedDeriv n (f (X ω)) x) P ∧
 iteratedDeriv n (fun z=>∫ω,B ω*f (X ω) z ∂P) x=∫ω,B ω*iteratedDeriv n (f (X ω)) x ∂P:=by
 obtain ⟨r,q,hr,hqi,hs,h⟩:=weighted P X hX hL B hB h1 hf
 have heq(ω):B ω*iteratedDeriv n (f (X ω)) x=(n.factorial:ℂ)*q ω n (fun _=>1):=by
   obtain ⟨r₀,_,p,_,_,_,hp,_⟩:=hf
   have hdiff:ContDiffAt ℂ n (f (X ω)) x:=(hp (X ω)).analyticAt.contDiffAt
   rw [←iteratedDeriv_const_mul hdiff (B ω),iteratedDeriv_eq_iteratedFDeriv,←(hs ω).factorial_smul (1:ℂ) n,nsmul_eq_mul]
 constructor
 · simp_rw [heq]
   exact ((ContinuousMultilinearMap.apply ℂ (fun _:Fin n=>ℂ) ℂ (fun _=>1)).integrable_comp (hqi n)).const_mul _
 · rw [iteratedDeriv_eq_iteratedFDeriv,←h.factorial_smul (1:ℂ) n,nsmul_eq_mul]
   simp only [integralFormalMultilinearSeries]
   rw [ContinuousMultilinearMap.integral_apply (hqi n),←integral_const_mul]
   exact integral_congr_ae (Eventually.of_forall (fun ω=>(heq ω).symm))
#print axioms weighted
#print axioms analytic
#print axioms derivN
end Vu.DefectSignedCMSMarkedSeries
