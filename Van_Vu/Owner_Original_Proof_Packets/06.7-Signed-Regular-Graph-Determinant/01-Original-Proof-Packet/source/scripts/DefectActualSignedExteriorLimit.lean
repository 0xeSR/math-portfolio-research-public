import scripts.DefectActualSignedHHWSwitch
import scripts.DefectActualSignedExteriorStationary
/-! Unconditional vanishing error of the literal HHW microscopic
exterior symmetry under actual phase and log-magnitude weights. -/
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior
open scoped Classical BigOperators Topology
open Vu.DefectActualSignedExteriorPhase Vu.DefectActualSignedHHWSwitch
open Vu.DefectActualSignedExteriorStationary Vu.DefectActualMicroscopicTransfer
open Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualSignedExteriorLimit
abbrev W {N d:ℕ}(u:ℝ)(s:EdgePairState N d):ℂ:=Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized N d (z s))
abbrev U {N d:ℕ}(w:ℂ)(s:EdgePairState N d):ℂ:=exterior s.val.1 s.val.2 w
abbrev X {N d:ℕ}(hn:0<N)(hd:3≤d):EdgePairState N d→GraphExteriorState:=microscopicEdgePairExterior hn 0 (densityZero d) 0 (densityZero_pos _ hd)
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [hG:∀n,Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d)]
 (u:ℝ)(w:ℕ→ℂ)(hw:∀n,(w n).im≠0)(F:ℕ→ℂ→GraphExteriorState→ℂ)(hF:∀n p x,‖F n p x‖≤1):
 let hn':∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 Tendsto (fun n=>(∫s,W u s*F n (U (w n) s) (action Q (X (hn' n) hd s)) ∂edgePairLaw (N n) d)-
 (∫s,W u s*F n (U (w n) s) (X (hn' n) hd s) ∂edgePairLaw (N n) d)) atTop (𝓝 0):=by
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
   (fun s=>(Vu.DefectLevyBridge.phase_norm u _).le) (F n) (hF n) (t/2) (half_pos ht).le
 apply h.trans_lt
 change t/2+2*((edgePairLaw (N n) d {s|¬Accepted s}).toReal+(edgePairLaw (N n) d).real {s|t/2<‖W u (proposalSwitch s)-W u s‖})<t
 change (edgePairLaw (N n) d).real {s|t/2<‖W u (proposalSwitch s)-W u s‖}<t/16 at b
 linarith only [a,b,ht]
#print axioms actual
end Vu.DefectActualSignedExteriorLimit
