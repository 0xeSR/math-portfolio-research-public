import scripts.DefectActualSignedFixedAnchorLimit
import scripts.DefectActualSignedSwitchInvariant
/-! The literal constructed exterior jet, with the two physical graph phase
marks attached, is stationary for the genuine conjugated real rotation. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis GeneralizedBulk.Gaussian GeneralizedBulk.External GeneralizedBulk.Exterior
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedWindowField Vu.DefectActualSignedSwitchWeakLimit Vu.DefectSignedTaggedExterior Vu.DefectActualSignedPhysicalTags
open scoped Topology Classical
namespace Vu.DefectActualSignedRotationLaw
variable {S I:Type*}[MeasurableSpace S][Countable I][Infinite I]
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hN:∀n,1<N n)(hi:Tendsto N atTop atTop)[hG:∀n,Nonempty (RegularGraph (N n) d)]
 (u:ℝ)(a:GraphNonreal)(r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(T:S→Tag)(mT:Measurable T)
 (hl:∀ᵐ s ∂π,anchoredLinearCoefficient (X s).scalar=0):
 let hn:=fun n=>Nat.zero_lt_one.trans (hN n)
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let J:=fun n=>Vu.DefectActualSignedPhysicalTags.tags (hn n) hd u a
 let B:=fun s=>((X s).scalar,T s)
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 let τ:=Vu.DefectSignedOrdinaryTaggedJet.tags π X hX hm p T a
 let jet:=gaussianExteriorJet π X hX hm p
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) (D.spectralRegularGraph (r n) ω)))) (π.map B)→
 ∀t:ℝ,Q.map (fun z=>(τ z,action (rotation t) (jet z)))=Q.map (fun z=>(τ z,jet z)):=by
 intro hn p D P J B Q τ jet hbase t
 let val:=gaussianExterior π X hX hm p
 let q:Mat:=GeneralizedSwitching.endpointPermutation
 have mτ:Measurable τ:=Vu.DefectSignedOrdinaryTaggedJet.mtags π X hX hm p T mT a
 have mv:Measurable val:=measurable_gaussianExterior π X hX hm p
 have mj:Measurable jet:=measurable_gaussianExteriorJet π X hX hm p
 letI:IsProbabilityMeasure Q:=by dsimp [Q];infer_instance
 letI (n:ℕ):Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph ((N ∘ r) n) d):=hG (r n)
 have hsv:Q.map (fun z=>(τ z,action q (val z)))=Q.map (fun z=>(τ z,val z)):=by
   apply Vu.DefectSignedTaggedExterior.unique;intro S0
   let w:=fun i:S0=>i.val
   let e:=finiteValueEvaluation w
   let c:=finiteExteriorAction q S0
   letI:TopologicalSpace.MetrizableSpace (S0→RawValue):=(rawFieldRealHomeomorph S0).isEmbedding.metrizableSpace
   letI:MetricSpace (S0→RawValue):=TopologicalSpace.metrizableSpaceMetric _
   let ν:=Q.map (fun z=>(τ z,e (val z)))
   have mν:Measurable (fun z=>(τ z,e (val z))):=mτ.prodMk ((measurable_finiteValueEvaluation w).comp mv)
   letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map mν.aemeasurable
   have hw:=Vu.DefectActualSignedFixedAnchorLimit.actual hd N hn hi u a r hr leaf w π X hX hm T mT hl hbase
   have hs:=Vu.DefectActualSignedSwitchInvariant.actual (N ∘ r) d hd (fun n=>hN (r n)) (hi.comp hr.tendsto_atTop) u (fun n=>(hpar (hn (r n)) hd a).val) (fun n=>(hpar (hn (r n)) hd a).property) e c (continuous_finiteExteriorAction q S0) (fun x=>rfl) ν hw
   rw [show ν=Q.map (fun z=>(τ z,e (val z))) by rfl,Measure.map_map (mk (continuous_finiteExteriorAction q S0).measurable) mν] at hs
   have ms:Measurable (fun z=>(τ z,action q (val z))):=mτ.prodMk ((measurable_action q).comp mv)
   have mv':Measurable (fun z=>(τ z,val z)):=mτ.prodMk mv
   rw [Measure.map_map (mk (measurable_finiteValueEvaluation w)) ms,Measure.map_map (mk (measurable_finiteValueEvaluation w)) mv'];exact hs
 have hsj:=lift Q τ mτ jet mj q (constructedJet_horizontalDifference_tendsto_ae π X hX hm p hl) hsv
 let jLaw:=Q.map (fun z=>(τ z,jet z))
 have mf:Measurable (fun z=>(τ z,jet z)):=mτ.prodMk mj
 have hk(q':Mat):jLaw.map (keep (action q'))=Q.map (fun z=>(τ z,action q' (jet z))):=by rw [show jLaw=Q.map (fun z=>(τ z,jet z)) by rfl,Measure.map_map (mk (measurable_action _)) mf];rfl
 have hq:jLaw.map (keep (action q))=jLaw:=(hk q).trans hsj
 have ho:jLaw.map (keep (action (ordinaryRotation t)))=jLaw:=Vu.DefectSignedOrdinaryTaggedJet.actual π X hX hm p T mT a t
 have hc:keep (A:=JetState NonrealSpectral) (action (rotation t))=(keep (action q)) ∘ (keep (action (ordinaryRotation t))) ∘ (keep (action q)):=by
   funext z;apply Prod.ext
   · rfl
   change action (rotation t) z.2=action q (action (ordinaryRotation t) (action q z.2))
   simp only [action_mul,←Matrix.mul_assoc,q,switch_ordinary_switch]
 rw [←hk,hc,←Measure.map_map (mk (measurable_action q)) ((mk (measurable_action _)).comp (mk (measurable_action q))),←Measure.map_map (mk (measurable_action _)) (mk (measurable_action q)),hq,ho,hq]
#print axioms actual
end Vu.DefectActualSignedRotationLaw
