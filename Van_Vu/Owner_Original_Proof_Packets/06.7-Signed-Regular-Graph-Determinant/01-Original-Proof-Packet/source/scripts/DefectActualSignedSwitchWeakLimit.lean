import scripts.DefectActualSignedExteriorJoint
import GeneralizedBulk.Analysis.TruncationConvergence
/-! The genuine switch with the fused exterior determinant phase and magnitude
test mark is asymptotically law-preserving jointly with any metrizable
observation of the exterior. No uniform continuity of a test is assumed. -/
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior GeneralizedBulk.External GeneralizedBulk.Analysis
open Vu.DefectActualSignedExteriorLimit Vu.DefectActualRegularSwitchLaw
open scoped Topology Classical
namespace Vu.DefectActualSignedSwitchWeakLimit
variable {E:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E][TopologicalSpace.SeparableSpace E]
def bundle {N d:ℕ}(h:0<N)(hd:3≤d)(u:ℝ)(w:ℂ)(e:GraphExteriorState→E)(s:EdgePairState N d): (ℂ × ℂ) × E:=((W u s,U w s),e (X h hd s))
def changed {N d:ℕ}(h:0<N)(hd:3≤d)(u:ℝ)(w:ℂ)(e:GraphExteriorState→E)(s:EdgePairState N d): (ℂ × ℂ) × E:=((W u s,U w s),e (action GeneralizedSwitching.endpointPermutation (X h hd s)))
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [hG:∀n,Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d)]
 (u:ℝ)(w:ℕ→ℂ)(hw:∀n,(w n).im≠0)(e:GraphExteriorState→E)
 (ν:Measure ((ℂ × ℂ) × E))[IsProbabilityMeasure ν]:
 let h:∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 WeakLawConverges (fun n=>(edgePairLaw (N n) d).map (bundle (h n) hd u (w n) e)) ν→
 WeakLawConverges (fun n=>(edgePairLaw (N n) d).map (changed (h n) hd u (w n) e)) ν:=by
 intro h hs
 letI:∀n,Nonempty (RegularGraph (N n) d):=hG
 letI (n:ℕ):Nonempty (EdgePairState (N n) d):=Vu.DefectActualSignedHHWSwitch.neState (h n) (by omega)
 let P:=fun n=>edgePairLaw (N n) d
 letI:∀n,IsProbabilityMeasure (P n):=fun n=>finiteUniform_isProbability _
 let f:=fun n=>changed (h n) hd u (w n) e
 let g:=fun n=>bundle (h n) hd u (w n) e ∘ proposalSwitch
 have hg(n):(P n).map (g n)=(P n).map (bundle (h n) hd u (w n) e):=by
   rw [show g n=bundle (h n) hd u (w n) e ∘ proposalSwitch by rfl,←Measure.map_map (measurable_of_finite _) (measurable_of_finite _),edgePairLaw_switch_invariant]
 have hh:=weakLaw_of_probability_truncations P ν f (fun _=>g) (fun _=>id) id
   (fun _=>measurable_of_finite _) (fun _ _=>measurable_of_finite _) (fun _=>measurable_id) measurable_id
 simp only [Measure.map_id] at hh
 apply hh
 · intro R;simpa only [hg] using hs
 · intro ε δ hε hδ;refine ⟨0,fun R hR=>?_⟩
   have hr:=edgePairLaw_rejection_tendsto_zero N h hi d (by omega)
   have ht:=Vu.DefectActualSignedHHWSwitch.actual N d hd hn hi u ε hε
   filter_upwards [hr.eventually_lt_const (half_pos hδ),ht.eventually_lt_const (half_pos hδ)] with n hrn htn
   let A:Set (EdgePairState (N n) d):={s|¬Accepted s}
   let B:Set (EdgePairState (N n) d):={s|ε<‖W u (proposalSwitch s)-W u s‖}
   have hsub:{s|ε<dist (f n s) (g n s)}⊆A∪B:=by
     intro s hs'
     by_cases ha:Accepted s
     · apply Or.inr;change ε<‖W u (proposalSwitch s)-W u s‖
       have hhX:X (h n) hd (proposalSwitch s)=action GeneralizedSwitching.endpointPermutation (X (h n) hd s):=microscopicEdgePairExterior_proposalSwitch _ _ _ _ _ s ha
       have hhU:U (w n) (proposalSwitch s)=U (w n) s:=Vu.DefectActualSignedExteriorPhase.actual s _ (hw n)
       change ε<dist (((W u s,U (w n) s),e (action GeneralizedSwitching.endpointPermutation (X (h n) hd s))) : (ℂ × ℂ) × E) ((W u (proposalSwitch s),U (w n) (proposalSwitch s)),e (X (h n) hd (proposalSwitch s))) at hs'
       rw [hhX,hhU,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,norm_sub_rev] at hs'
       exact hs'
     · exact Or.inl ha
   have hk:=((ENNReal.toReal_mono (measure_ne_top (P n) _) (measure_mono hsub)).trans (measureReal_union_le (μ:=P n) A B))
   change (P n).real A<δ/2 at hrn;change (P n).real B<δ/2 at htn
   exact hk.trans (by linarith only [hrn,htn])
 · intro ε δ hε hδ;apply Eventually.of_forall;intro R
   have he:{x:(ℂ × ℂ) × E|ε<dist x x}=∅:=by ext x;simp [not_lt.mpr hε.le]
   change ν.real {x|ε<dist x x}≤δ;simpa only [he,measureReal_empty] using hδ.le
#print axioms actual
end Vu.DefectActualSignedSwitchWeakLimit
