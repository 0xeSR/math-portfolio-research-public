import scripts.DefectActualSwitchTransportODE
import scripts.DefectActualTracePositiveHeightContinuity
/-! The finite switched transport residual is a function of the graph
law alone at each height, no matter which admissibility clipping has
been used for the estimates. Its continuity does not require a
continuous integer radius, event or moving proposal filter. -/
noncomputable section
open LocalLaw Filter Set
open scoped BigOperators Classical Topology
open Vu.DefectActualSwitchTransportODE Vu.DefectActualPotentialDeriv Vu.DefectUniformGraphEndpoint
 Vu.DefectUniformGraphTransportLedger Vu.DefectGeometryConditionedBand Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualUniversalResidual
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def physical (p:Graph N d→Prop)(u η:ℝ):ℂ:=
   (u:ℂ)*Complex.I/(Real.sqrt (Real.log (N:ℝ)):ℂ)*traceDrift p u η-rate N d u η • conditionedChar N d p u η
theorem identify (p:Graph N d→Prop)(q:Proposal N d→Prop)[Nonempty (GoodProposal p)]
   (u η:ℝ)(hn:1<N)(hd:3≤d)(hη:0<η):transportResidual p q u η=physical p u η:=by
 have h:rate N d u η • conditionedChar N d p u η+transportResidual p q u η=(u:ℂ)*Complex.I/(Real.sqrt (Real.log (N:ℝ)):ℂ)*traceDrift p u η:=
   (actual_switch_transport_ode p q u η hn hd hη).unique (conditionedChar_deriv N d p u η hd hη)
 unfold physical;rw [←h];abel
theorem independent (p:Graph N d→Prop)(q r:Proposal N d→Prop)[Nonempty (GoodProposal p)]
   (u η:ℝ)(hn:1<N)(hd:3≤d)(hη:0<η):transportResidual p q u η=transportResidual p r u η:=
 (identify p q u η hn hd hη).trans (identify p r u η hn hd hη).symm
theorem cd (G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η):ContinuousAt (fun x=>centeredLogDerivative N d x G) η:=by
 let n:ℝ:=N
 have hform:(fun x=>centeredLogDerivative N d x G)=(fun x=>n*((signal G x).im-cavityU d x/(1+(cavityU d x)^2))):=by
   funext x;unfold centeredLogDerivative signal
   change _=n*((_/(n:ℂ)).im-_)
   rw [Complex.div_ofReal_im]
   let v:=((Vu.DefectActualSimpleSwitchRatio.shifted G x)⁻¹).trace.im
   let a:=cavityU d x/(1+cavityU d x^2)
   change v-n*a=n*(v/n-a);rw [mul_sub];congr 1
   have hz:n≠0:=by unfold n;exact_mod_cast hn.ne'
   field_simp
 rw [hform];have ht:ContinuousAt (fun x=>(signal G x).im) η:=Complex.continuous_im.continuousAt.comp (Vu.DefectActualTracePositiveHeightContinuity.trace G η hη)
 have hu:=Vu.DefectTransportCoefficient.cavityU_continuousAt d η hd hη.le
 exact continuousAt_const.mul (ht.sub (hu.div (continuousAt_const.add (hu.pow 2)) (by positivity)))
theorem continuousAt_physical (p:Graph N d→Prop)(u η:ℝ)(hn:1<N)(hd:3≤d)(hη:0<η):ContinuousAt (physical p u) η:=by
 have hstep(g:Graph N d):ContinuousAt (fun t=>Vu.DefectLevyBridge.phase u (heightNormalized N d t g)) η:=by
   have hh:ContinuousAt (fun t=>heightNormalized N d t g) η:=(heightNormalized_deriv N d g η hd hη).continuousAt
   unfold Vu.DefectLevyBridge.phase;fun_prop
 have ht:ContinuousAt (traceDrift p u) η:=by
   unfold traceDrift goodExpect;simp only [Fintype.expect_eq_sum_div_card]
   apply ContinuousAt.div_const;apply tendsto_finset_sum Finset.univ;intro g _
   exact (Complex.continuous_ofReal.continuousAt.comp (cd g.val η (by omega) hd hη)).mul (hstep g.val)
 have hφ:ContinuousAt (conditionedChar N d p u) η:=(conditionedChar_deriv N d p u η hd hη).continuousAt
 have hr:=Vu.DefectTransportCoefficient.rate_continuousAt N d u η hn hd hη
 unfold physical;exact (continuousAt_const.mul ht).sub (hr.smul hφ)
theorem continuousOn (p:Graph N d→Prop)(u lo H:ℝ)(hn:1<N)(hd:3≤d)(hlo:0<lo):
 ContinuousOn (physical p u) (Icc lo H):=fun t ht=>(continuousAt_physical p u t hn hd (hlo.trans_le ht.1)).continuousWithinAt
#print axioms identify
#print axioms independent
#print axioms cd
#print axioms continuousAt_physical
#print axioms continuousOn
end Vu.DefectActualUniversalResidual
