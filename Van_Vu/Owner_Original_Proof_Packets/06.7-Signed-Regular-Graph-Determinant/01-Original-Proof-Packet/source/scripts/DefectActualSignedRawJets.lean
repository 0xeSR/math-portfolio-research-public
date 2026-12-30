import scripts.DefectActualSignedPairedValues
import scripts.DefectActualSignedMarkedPresentation
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel Vu.DefectSignedMarkedWindowSource
open scoped Topology BigOperators Classical
open Vu.DefectActualSignedWindowField
namespace Vu.DefectActualSignedRawJets
open Vu.DefectActualSignedConstructedJets GeneralizedBulk.Exterior
set_option maxHeartbeats 1700000
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(K:ℝ)(hK:∀n x,‖J n x‖≤K)
 (r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)(w:V→GraphNonreal)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(Jlim:S→ℂ × ℂ)(hJlim:Measurable Jlim):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let B:=fun s:S=>((X s).scalar,Jlim s)
 let ρ:=π.map B
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))) ρ →
 WeakLawConverges (fun n=>(P.prod (uniformOrientedProposals (N (r n)) d)).map (fun z=>(J (r n) z.1,finiteValueJet (fun i=>(w i).val) (D.rawCoordinateExtension (r n) 0 p.scale 0 z) (D.rawCoordinateDerivative (r n) 0 p.scale z))))
 ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(Jlim z.1,finiteValueJet (fun i=>(w i).val) (Z π X hX hm p z) (L π X hX hm p z)))):=by
 intro p D P B ρ hbase
 let D':=D.reindex r hr
 let Pn:=fun n=>P.prod (uniformOrientedProposals (N (r n)) d)
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (Pn n):=fun n=>inferInstance
 letI:IsProbabilityMeasure Q:=by dsimp [Q];infer_instance
 have hB:Measurable B:=(PresentedState.measurable_scalar.comp hX).prodMk hJlim
 letI:IsProbabilityMeasure ρ:=isProbabilityMeasure_map hB.aemeasurable
 let ν:=ρ.map Prod.fst
 letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map measurable_fst.aemeasurable
 have hscalar:WeakLawConverges (fun n=>P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale 0)) ν:=by
   have h:=weakLaw_map _ _ hbase Prod.fst continuous_fst
   have he(n):(P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))).map Prod.fst=P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale 0):=by
     have hm:Measurable (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω)):=(D.measurable_microscopicCountingState _ _ _ _).prodMk (hJ (r n))
     rw [Measure.map_map measurable_fst hm];rfl
   simpa only [he] using h
 have ht:=D.microscopic_anchor_uniform_tails_of_scalar_weak P r 0 p.scale 0 ν hscalar
 apply Vu.DefectSignedMarkedJetTransfer.transfer Pn Q (fun i=>(w i).val)
  (fun n=>D.rawCoordinateExtension (r n) 0 p.scale 0) (fun n=>D.rawCoordinateDerivative (r n) 0 p.scale)
  (Z π X hX hm p) (L π X hX hm p) (fun n z=>J (r n) z.1) (fun z=>Jlim z.1)
  (fun n=>(hJ (r n)).comp measurable_fst) (hJlim.comp measurable_fst)
  (fun n u=>D.measurable_rawCoordinateExtension (r n) 0 p.scale 0 u) (fun n u=>D.measurable_rawCoordinateDerivative (r n) 0 p.scale u)
  (mZ π X hX hm p) (mL π X hX hm p) (fun R=>Vu.DefectActualSignedPairedValues.actual hd N hn hi J hJ K hK r hr leaf w R π X hX hm Jlim hJlim hbase)
  (fun n=>D'.resolventJetEnvelope n 0 p.scale) (rawJetDifferenceConstant w) (rawJetDifferenceConstant_nonneg w)
  (D'.resolventJetEnvelope_uniform_tails P (by omega) 0 p.scale 0 ht)
  (fun R n z=>D'.rawValueJet_difference_error_le w n R 0 p.scale 0 z)
  ((deriv π X hX hm p).mono (fun z hz i j=>hz _ (w i).property j))
#print axioms actual
end Vu.DefectActualSignedRawJets
