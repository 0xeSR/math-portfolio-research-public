import scripts.DefectActualSignedPhysicalTags
import scripts.DefectSignedOrdinaryTaggedJet
/-! For any finite list of query points, including lists not containing the
physical charge anchor, the true graph converges to the constructed tagged
exterior. The extra anchor occupies an independent Option slot pre-projection. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis GeneralizedBulk.Gaussian GeneralizedBulk.External GeneralizedBulk.Exterior
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedWindowField Vu.DefectActualSignedConstructedJets Vu.DefectActualSignedExteriorFiniteLaw Vu.DefectActualSignedPhysicalTags Vu.DefectActualSignedSwitchWeakLimit Vu.DefectSignedTaggedExterior
open scoped Topology Classical
namespace Vu.DefectActualSignedFixedAnchorLimit
variable {S I V:Type*}[MeasurableSpace S][Countable I][Infinite I][Fintype V]
theorem target_eq (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) P)(p:Parameters)(w:V→GraphNonreal)(j:V)(T:S→Tag):
 target P X hX hm p w j T=fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags P X hX hm p T (w j) z,finiteValueEvaluation w (gaussianExterior P X hX hm p z)):=by
 funext z;apply Prod.ext
 · rfl
 funext i
 let v:=finiteValueJet (fun i=>(w i).val) (Z P X hX hm p z) (L P X hX hm p z)
 have hM:finiteRawJetMatrix v i false=constructedMatrix P X hX hm p z (w i):=by ext a b;simp only [finiteRawJetMatrix,v,finiteValueJet,Bool.false_eq_true,↓reduceIte,Z,(w i).property,↓reduceDIte];rfl
 have hL:finiteRawJetMatrix v i true=constructedDerivative P X hX hm p z (w i):=by ext a b;simp only [finiteRawJetMatrix,v,finiteValueJet,↓reduceIte,L,(w i).property,↓reduceDIte];rfl
 change (rawExteriorScalar (v (i,false,Sum.inl ())) (finiteRawJetMatrix v i false) (finiteRawJetMatrix v i true),rawExterior (finiteRawJetMatrix v i false))=_
 rw [hM,hL];simp only [v,finiteValueJet,Bool.false_eq_true,↓reduceIte,Z,(w i).property,↓reduceDIte];rfl
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (u:ℝ)(a:GraphNonreal)(r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)(w:V→GraphNonreal)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(T:S→Tag)(mT:Measurable T)
 (hl:∀ᵐ s ∂π,anchoredLinearCoefficient (X s).scalar=0):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let J:=fun n=>Vu.DefectActualSignedPhysicalTags.tags (hn n) hd u a
 let B:=fun s=>((X s).scalar,T s)
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) (D.spectralRegularGraph (r n) ω)))) (π.map B)→
 WeakLawConverges (fun n=>(edgePairLaw (N (r n)) d).map (bundle (hn (r n)) hd u (hpar (hn (r n)) hd a).val (finiteValueEvaluation w)))
  ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags π X hX hm p T a z,finiteValueEvaluation w (gaussianExterior π X hX hm p z)))):=by
 intro p D P J B hbase
 let v:Option V→GraphNonreal:=fun o=>o.elim a w
 have hw:=Vu.DefectActualSignedExteriorFiniteLaw.actual hd N hn hi J 1 (fun n=>bound (hn n) hd u a) r hr leaf v none π X hX hm T mT hl hbase
 have he:∀n,source (hn (r n)) p v none (J (r n))=bundle (hn (r n)) hd u (hpar (hn (r n)) hd a).val (finiteValueEvaluation v):=fun n=>source_eq _ _ _ _ _
 simp only [target_eq] at hw
 let f:=keep (fun v:Option V→RawValue=>fun i:V=>v (some i))
 have hf:Continuous f:=continuous_fst.prodMk ((continuous_pi (fun i=>continuous_apply (some i))).comp continuous_snd)
 have hk:=weakLaw_map _ _ hw f hf
 have hq:Measurable (fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags π X hX hm p T (v none) z,finiteValueEvaluation v (gaussianExterior π X hX hm p z))):=(Vu.DefectSignedOrdinaryTaggedJet.mtags π X hX hm p T mT (v none)).prodMk ((measurable_finiteValueEvaluation v).comp (measurable_gaussianExterior π X hX hm p))
 have eN(n):((edgePairLaw (N (r n)) d).map (source (hn (r n)) p v none (J (r n)))).map f=(edgePairLaw (N (r n)) d).map (bundle (hn (r n)) hd u (hpar (hn (r n)) hd a).val (finiteValueEvaluation w)):=by
   rw [Measure.map_map hf.measurable (measurable_of_finite _),he];rfl
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 let g:=fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags π X hX hm p T (v none) z,finiteValueEvaluation v (gaussianExterior π X hX hm p z))
 have eT:(Q.map g).map f=Q.map (fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags π X hX hm p T a z,finiteValueEvaluation w (gaussianExterior π X hX hm p z))):=by
   rw [Measure.map_map hf.measurable (show Measurable g from hq)];rfl
 change WeakLawConverges (fun n=>((edgePairLaw (N (r n)) d).map (source (hn (r n)) p v none (J (r n)))).map f) ((Q.map g).map f) at hk
 simpa only [eN,eT] using hk
#print axioms target_eq
#print axioms actual
end Vu.DefectActualSignedFixedAnchorLimit
