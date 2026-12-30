import scripts.DefectActualPhysicalTransportResidual
import scripts.DefectActualFixedMicroscopicEndpoint
/-! Conditional only on the compact-height endpoint, the actual
random-regular-graph two-switch ODE proves the lower-band characteristic
limit. The only other input to magnitude is the intermediate displacement. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Classical
open Vu.DefectActualBicyclicFlux Vu.DefectActualTraceWindowEnvelope
 Vu.DefectGeometryConditionedBand Vu.DefectActualUniversalResidual Vu.DefectTransportCoefficient
 Vu.DefectUniformGraphTransportLedger Vu.DefectOrderedUpperBand Vu.DefectUniformGraphEndpoint
 Vu.DefectActualMicroscopicTransfer
namespace Vu.DefectActualOrderedTransportAssembly
def geo (N d:ℕ):RegularGraph N d→Prop:=good (LocalLaw.logarithmicRadius ((1/2:ℝ)/4) d N)
theorem ordered (N:ℕ→ℕ)(d:ℕ)(u ε δ:ℝ)(hd:3≤d)(hn:∀n,1<N n)(hlim:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) d)](he:0<ε)(hδ:0<δ):
 ∃H:ℝ,0<H ∧ H≤1 ∧ H<δ ∧∀ᶠ n in atTop,(∫η in (etaLower (N n) 401)..H,‖physical (geo (N n) d) u η‖)≤ε:=by
 have hw:=Vu.DefectActualPhysicalTransportResidual.integral d (1/2) (1/128) (1/256) u hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ε he
 obtain ⟨p,hp,q,hq,hrow⟩:=eventually_prod_iff.mp hw
 obtain ⟨a,ha,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
 let t:=min a (min δ 1);let H:=t/2
 have ht:0<t:=lt_min ha (lt_min hδ zero_lt_one)
 have hH:0<H:=half_pos ht;have hHt:H<t:=half_lt_self ht
 have hHa:H<a:=hHt.trans_le (min_le_left _ _)
 have hHd:H<δ:=hHt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have hH₁:H≤1:=hHt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
 refine ⟨H,hH,hH₁,hHd,?_⟩
 filter_upwards [hlim.eventually hp,fixed_upper_eventual_order N 401 H hn hlim hH] with n hp' ho
 exact (hrow hp' (hinc ⟨hH,hHa⟩) (inferInstance:Nonempty (RegularGraph (N n) d)) ho).le
def build (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hlim:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) d)]
 (coarse:∀H:ℝ,0<H→H≤1→∀u:ℝ,Tendsto (fun n=>charAtHeight (N n) d u H) atTop (𝓝 1)):
 GeometryOrderedTransport N d 401 where
 good n:=geo (N n) d
 bad_tends_zero:=(Vu.DefectActualGeometryMass.actual_bad d (1/2) hd (by norm_num) (by norm_num)).comp hlim
 maxHeight:=1
 maxHeight_pos:=zero_lt_one
 residual _ u n:=physical (geo (N n) d) u
 conditioned_ode:=by
   intro H _ _ u;apply Eventually.of_forall;intro n η hm
   have hη:0<η:=(etaLower_pos (N n) 401 (hn n)).trans_le hm.1
   convert conditionedChar_deriv (N n) d (geo (N n) d) u η hd hη using 1
   unfold physical Vu.DefectActualSwitchTransportODE.traceDrift;abel
 residual_continuous:=by
   intro H _ _ u;exact Eventually.of_forall (fun n=>Vu.DefectActualUniversalResidual.continuousOn (geo (N n) d) u _ H (hn n) hd (etaLower_pos (N n) 401 (hn n)))
 residual_ordered_small:=fun u ε he δ hδ=>ordered N d u ε δ hd hn hlim he hδ
 coarse_fixed_limit:=coarse
theorem reduction (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hlim:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)]
 (Y:ℝ)(hY:0<Y)(coarse:∀H:ℝ,0<H→H≤1→∀u:ℝ,Tendsto (fun n=>charAtHeight (N n) d u H) atTop (𝓝 1))
 (meso:∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d 401 g|}) atTop (𝓝 0)):
 Tendsto (fun n=>realLaw (N n) d) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧ Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|detReal g=0}) atTop (𝓝 0):=by
 letI:∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d):=hh
 exact actual_magnitude_limit_from_conditioned_graph_inputs N d 401 Y hd hY hn hlim (build N d hd hn hlim coarse)
   (Vu.DefectActualPhysicalGraphGap.actual d hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hlim)
   (Vu.DefectActualFixedMicroscopicEndpoint.cap d hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hlim) meso
#print axioms ordered
#print axioms build
#print axioms reduction
end Vu.DefectActualOrderedTransportAssembly
