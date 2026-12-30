import scripts.DefectActualSignedExteriorLimit
import GeneralizedBulk.Graph.MicroscopicExterior
import GeneralizedBulk.Graph.FiniteVariance
/-! The finite exterior-phase-weighted law, before taking a microscopic
subsequence. The magnitude mark enters linearly, enough for the signed
Fourier coefficient, so no phase or sign independence is used. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior
open scoped Classical BigOperators Topology
open Vu.DefectActualSignedExteriorPhase
namespace Vu.DefectActualSignedExteriorJoint
variable {N d:ℕ}
abbrev Q:Mat:=GeneralizedSwitching.endpointPermutation
theorem finite [Nonempty (EdgePairState N d)](X:EdgePairState N d→GraphExteriorState)(hX:∀s,Accepted s→X (proposalSwitch s)=action Q (X s))
 (U W:EdgePairState N d→ℂ)(hU:∀s,U (proposalSwitch s)=U s)
 (F:ℂ→ℂ→GraphExteriorState→ℂ)(hF:∀w u x,‖F w u x‖≤1)(hLip:∀a b u x,‖F a u x-F b u x‖≤‖a-b‖)(ε:ℝ)(hε:0≤ε):
 ‖(∫s,F (W s) (U s) (action Q (X s)) ∂edgePairLaw N d)-(∫s,F (W s) (U s) (X s) ∂edgePairLaw N d)‖≤
 ε+2*((edgePairLaw N d).real {s|¬Accepted s}+(edgePairLaw N d).real {s|ε<‖W (proposalSwitch s)-W s‖}):=by
 let μ:=edgePairLaw N d
 letI:IsProbabilityMeasure μ:=finiteUniform_isProbability _
 let f:=fun s=>F (W s) (U s) (action Q (X s))
 let k:=fun s=>F (W s) (U s) (X s)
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
     have H₁:‖f s‖≤1:=hF _ _ _
     have H₂:‖g s‖≤1:=hF _ _ _
     linarith only [norm_sub_le (f s) (g s),H₁,H₂,hε]
   · rw [indicator_of_not_mem hs,add_zero]
     have ha:Accepted s:=by by_contra h;exact hs (Or.inl h)
     have hb:‖W s-W (proposalSwitch s)‖≤ε:=by rw [norm_sub_rev];exact le_of_not_gt (fun h=>hs (Or.inr h))
     change ‖F (W s) (U s) (action Q (X s))-F (W (proposalSwitch s)) (U (proposalSwitch s)) (X (proposalSwitch s))‖≤ε
     rw [hX s ha,hU s];exact (hLip _ _ _ _).trans hb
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
open Vu.DefectActualSignedExteriorLimit Vu.DefectActualSignedHHWSwitch Vu.DefectActualRegularSwitchLaw
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [hG:∀n,Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d)]
 (u:ℝ)(w:ℕ→ℂ)(hw:∀n,(w n).im≠0)(F:ℕ→ℂ→ℂ→GraphExteriorState→ℂ)(hF:∀n a p x,‖F n a p x‖≤1)(hLip:∀n a b p x,‖F n a p x-F n b p x‖≤‖a-b‖):
 let hn':∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 Tendsto (fun n=>(∫s,F n (W u s) (U (w n) s) (action Q (X (hn' n) hd s)) ∂edgePairLaw (N n) d)-
 (∫s,F n (W u s) (U (w n) s) (X (hn' n) hd s) ∂edgePairLaw (N n) d)) atTop (𝓝 0):=by
 intro hn'
 letI:∀n,Nonempty (RegularGraph (N n) d):=hG
 letI (n:ℕ):Nonempty (EdgePairState (N n) d):=neState (hn' n) (by omega)
 have hr:=edgePairLaw_rejection_tendsto_zero N hn' hi d (by omega)
 apply Metric.tendsto_nhds.mpr;intro t ht
 have h₁:=Vu.DefectActualSignedHHWSwitch.actual N d hd hn hi u (t/2) (half_pos ht)
 filter_upwards [hr.eventually_lt_const (show 0<t/16 by positivity),h₁.eventually_lt_const (show 0<t/16 by positivity)] with n a b
 rw [dist_zero_right]
 have h:=finite (X (hn' n) hd) (fun s hs=>microscopicEdgePairExterior_proposalSwitch _ _ _ _ _ s hs)
   (U (w n)) (W u) (fun s=>Vu.DefectActualSignedExteriorPhase.actual s _ (hw n))
   (F n) (hF n) (hLip n) (t/2) (half_pos ht).le
 apply h.trans_lt
 change t/2+2*((edgePairLaw (N n) d {s|¬Accepted s}).toReal+(edgePairLaw (N n) d).real {s|t/2<‖W u (proposalSwitch s)-W u s‖})<t
 change (edgePairLaw (N n) d).real {s|t/2<‖W u (proposalSwitch s)-W u s‖}<t/16 at b
 linarith only [a,b,ht]
#print axioms actual
end Vu.DefectActualSignedExteriorJoint
