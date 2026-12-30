import scripts.DefectSignedSourceMoments
import BourgadeHuang.RationalBulk.ExponentialSources
/-! Bounded-mark pullback version of the Bourgade-Huang compact-source
domination lemma. The scalar state has its actual anchored Sine law. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
open scoped Topology BigOperators Classical
namespace Vu.DefectSignedSourceLimits
variable {Ω:Type*}[MeasurableSpace Ω]
theorem limit(P:Measure Ω)(s:Ω→AnchoredCountingState)(ms:Measurable s)(hL:P.map s=Vu.DefectSignedCMSMarkedSeries.law)(M:Ω→ℂ)(hM:∀ᵐ z ∂P,‖M z‖≤1)
 (H:AnchoredCountingState→ℂ)(hH:AnchoredGrowth H 2)(Xn Jn:ℕ→AnchoredCountingState→ℂ)(X J:AnchoredCountingState→ℂ)
 (C D:ℝ)(hC:0≤C)(hD:0≤D)
 (hXn:∀n x,‖Xn n x‖≤C*(1+‖x.val.2‖))(hJn:∀n x,‖Jn n x‖≤D*(1+‖x.val.2‖))
 (hX:∀x,Tendsto (fun n=>Xn n x) atTop (𝓝 (X x)))(hJ:∀x,Tendsto (fun n=>Jn n x) atTop (𝓝 (J x)))
 (hz:∀n,Integrable (fun z=>M z*((H (s z)+Jn n (s z))*Complex.exp (Xn n (s z)))) P ∧
 (∫z,M z*((H (s z)+Jn n (s z))*Complex.exp (Xn n (s z))) ∂P)=0):
 Integrable (fun z=>M z*((H (s z)+J (s z))*Complex.exp (X (s z)))) P ∧
 (∫z,M z*((H (s z)+J (s z))*Complex.exp (X (s z))) ∂P)=0:=by
 obtain ⟨A,hA,hAb⟩:=hH
 let F:=fun n x=>(H x+Jn n x)*Complex.exp (Xn n x)
 let G:=fun x=>(H x+J x)*Complex.exp (X x)
 let B:=fun x:AnchoredCountingState=>((A+D)*Real.exp C)*(1+‖x.val.2‖)^2*Real.exp (C*‖x.val.2‖)
 obtain ⟨a,ha,he⟩:=sineBetaAnchoredLaw_exponentialSquare (1:ℚ) (by norm_num)
 have hb:Integrable B Vu.DefectSignedCMSMarkedSeries.law:=integrable_anchor_polynomial_exp _ ha he (mul_nonneg (add_nonneg hA hD) (Real.exp_nonneg C)) 2 C
 rw [←hL] at hb
 have hB:Integrable (fun z=>B (s z)) P:=hb.comp_measurable ms
 have hf(n:ℕ)(x:AnchoredCountingState):‖F n x‖≤B x:=by
   have hpow:1+‖x.val.2‖≤(1+‖x.val.2‖)^2:=by nlinarith [norm_nonneg x.val.2]
   have hh:‖H x+Jn n x‖≤(A+D)*(1+‖x.val.2‖)^2:=(norm_add_le _ _).trans ((add_le_add (hAb x) ((hJn n x).trans (mul_le_mul_of_nonneg_left hpow hD))).trans_eq (by ring))
   calc
     _≤((A+D)*(1+‖x.val.2‖)^2)*Real.exp (C*(1+‖x.val.2‖)):=by dsimp only [F];rw [norm_mul];exact mul_le_mul hh ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hXn n x))) (norm_nonneg _) (by positivity)
     _=B x:=by dsimp [B];rw [mul_add C,mul_one,Real.exp_add];ring
 let f:=fun n z=>M z*F n (s z);let g:=fun z=>M z*G (s z)
 have hlim(z):Tendsto (fun n=>f n z) atTop (𝓝 (g z)):=((tendsto_const_nhds.add (hJ (s z))).mul ((Complex.continuous_exp.tendsto _).comp (hX (s z)))).const_mul _
 have bounds(n):∀ᵐ z ∂P,‖f n z‖≤B (s z):=hM.mono (fun z ht=>by change ‖M z*F n (s z)‖≤_;rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hf n (s z)))
 have mg:AEStronglyMeasurable g P:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hz n).1.aestronglyMeasurable) (Eventually.of_forall hlim)
 have hi:=hB.mono' mg (hM.mono (fun z ht=>le_of_tendsto (hlim z).norm (Eventually.of_forall (fun n=>by change ‖M z*F n (s z)‖≤_;rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hf n (s z))))))
 have hh:=tendsto_integral_of_dominated_convergence (fun z=>B (s z)) (fun n=>(hz n).1.aestronglyMeasurable) hB bounds (Eventually.of_forall hlim)
 have hzero(n:ℕ):(∫z,f n z ∂P)=0:=(hz n).2
 change Tendsto (fun n=>∫z,f n z ∂P) atTop (𝓝 (∫z,g z ∂P)) at hh
 simp only [hzero] at hh
 exact ⟨hi,tendsto_nhds_unique hh tendsto_const_nhds⟩
#print axioms limit
end Vu.DefectSignedSourceLimits
