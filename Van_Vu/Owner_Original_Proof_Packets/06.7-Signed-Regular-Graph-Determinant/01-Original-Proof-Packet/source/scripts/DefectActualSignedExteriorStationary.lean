import scripts.DefectActualSignedExteriorPhase
import GeneralizedBulk.Graph.MicroscopicExterior
import GeneralizedBulk.Graph.FiniteVariance
/-! The finite exterior-phase-weighted law, before taking a microscopic
subsequence. The magnitude mark enters linearly, enough for the signed
Fourier coefficient, so no phase or sign independence is used. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior
open scoped Classical BigOperators Topology
open Vu.DefectActualSignedExteriorPhase
namespace Vu.DefectActualSignedExteriorStationary
variable {N d:ℕ}
abbrev Q:Mat:=GeneralizedSwitching.endpointPermutation
theorem finite [Nonempty (EdgePairState N d)](X:EdgePairState N d→GraphExteriorState)(hX:∀s,Accepted s→X (proposalSwitch s)=action Q (X s))
 (U W:EdgePairState N d→ℂ)(hU:∀s,U (proposalSwitch s)=U s)(hW:∀s,‖W s‖≤1)
 (F:ℂ→GraphExteriorState→ℂ)(hF:∀u x,‖F u x‖≤1)(ε:ℝ)(hε:0≤ε):
 ‖(∫s,W s*F (U s) (action Q (X s)) ∂edgePairLaw N d)-(∫s,W s*F (U s) (X s) ∂edgePairLaw N d)‖≤
 ε+2*((edgePairLaw N d).real {s|¬Accepted s}+(edgePairLaw N d).real {s|ε<‖W (proposalSwitch s)-W s‖}):=by
 let μ:=edgePairLaw N d
 letI:IsProbabilityMeasure μ:=finiteUniform_isProbability _
 let f:=fun s=>W s*F (U s) (action Q (X s))
 let k:=fun s=>W s*F (U s) (X s)
 let g:=fun s=>k (proposalSwitch s)
 let A:Set (EdgePairState N d):={s|¬Accepted s}
 let B:Set (EdgePairState N d):={s|ε<‖W (proposalSwitch s)-W s‖}
 let S:=A∪B
 have hcomp:(∫s,g s ∂μ)=∫s,k s ∂μ:=by
   change (∫s,g s ∂finiteUniform (EdgePairState N d))=∫s,k s ∂finiteUniform (EdgePairState N d)
   rw [integral_finiteUniform_complex,integral_finiteUniform_complex];unfold complexAverage
   congr 1;exact Equiv.sum_comp (proposalSwitchEquiv N d) k
 have hsz(s):‖f s-g s‖≤ε+S.indicator (fun _=>(2:ℝ)) s:=by
   by_cases hs:s∈S
   · rw [indicator_of_mem hs]
     have H₁:‖f s‖≤1:=by change ‖W s*F (U s) (action Q (X s))‖≤1;rw [norm_mul];simpa using mul_le_mul (hW _) (hF _ _) (norm_nonneg _) zero_le_one
     have H₂:‖g s‖≤1:=by change ‖W _*F _ _‖≤_;rw [norm_mul];simpa using mul_le_mul (hW _) (hF _ _) (norm_nonneg _) zero_le_one
     linarith only [norm_sub_le (f s) (g s),H₁,H₂,hε]
   · rw [indicator_of_not_mem hs,add_zero]
     have ha:Accepted s:=by by_contra h;exact hs (Or.inl h)
     have hb:‖W s-W (proposalSwitch s)‖≤ε:=by rw [norm_sub_rev];exact le_of_not_gt (fun h=>hs (Or.inr h))
     change ‖W s*F (U s) (action Q (X s))-W (proposalSwitch s)*F (U (proposalSwitch s)) (X (proposalSwitch s))‖≤ε
     rw [hX s ha,hU,←sub_mul,norm_mul]
     exact (mul_le_mul_of_nonneg_left (hF _ _) (norm_nonneg _)).trans (by simpa using hb)
 have hS:MeasurableSet S:=S.toFinite.measurableSet
 have hI:Integrable (fun s=>ε+S.indicator (fun _=>(2:ℝ)) s) μ:=integrable_finiteUniform_real _
 have hh:=norm_integral_le_of_norm_le (μ:=μ) (f:=fun s=>f s-g s) hI (Eventually.of_forall hsz)
 have hfi:Integrable f μ:=integrable_finiteUniform_complex _
 have hgi:Integrable g μ:=integrable_finiteUniform_complex _
 have hsi:Integrable (S.indicator (fun _=>(2:ℝ))) μ:=integrable_finiteUniform_real _
 change ‖∫s,f s-g s ∂μ‖≤∫s,ε+S.indicator (fun _=>(2:ℝ)) s ∂μ at hh
 rw [integral_sub hfi hgi,hcomp,integral_add (integrable_const _) hsi,integral_const,integral_indicator_const _ hS] at hh
 simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul] at hh
 have hle:=measureReal_union_le (μ:=μ) A B
 exact hh.trans (by change ε+μ.real (A∪B)*2≤ε+2*(μ.real A+μ.real B);linarith only [hle])
#print axioms finite
end Vu.DefectActualSignedExteriorStationary
