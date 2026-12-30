import scripts.DefectActualSignedConstructedJets
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel Vu.DefectSignedMarkedWindowSource
open scoped Topology BigOperators Classical
open Vu.DefectActualSignedWindowField
namespace Vu.DefectActualSignedPairedValues
open Vu.DefectActualSignedConstructedJets GeneralizedBulk.Exterior
set_option maxHeartbeats 1700000
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
def coords {V:Type*}(w:V→GraphNonreal)(z:C.B × (V→EndpointMatrix)):
 (ℂ × ℂ) × (V→RawComplexCoordinate→ℂ):=(z.1.2,stateRawCoordinates w (z.1.1,z.2))
theorem ccoords {V:Type*}(w:V→GraphNonreal):Continuous (coords w):=
 (continuous_snd.comp continuous_fst).prodMk ((continuous_stateRawCoordinates w).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(K:ℝ)(hK:∀n x,‖J n x‖≤K)
 (r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)(w:V→GraphNonreal)(R:ℕ)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(Jlim:S→ℂ × ℂ)(hJlim:Measurable Jlim):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let B:=fun s:S=>((X s).scalar,Jlim s)
 let ρ:=π.map B
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))) ρ →
 WeakLawConverges (fun n=>(P.prod (uniformOrientedProposals (N (r n)) d)).map (fun z=>(J (r n) z.1,finitePairedValues (fun i=>(w i).val) (1/((R:ℝ)+1)) (D.rawCoordinateExtension (r n) 0 p.scale 0 z))))
 ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(Jlim z.1,finitePairedValues (fun i=>(w i).val) (1/((R:ℝ)+1)) (Z π X hX hm p z)))):=by
 intro p D P B ρ hbase
 let w':=pairedSpectral w R
 let Pn:=fun n=>P.prod (uniformOrientedProposals (N (r n)) d)
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 let fN:=fun n=>Vu.DefectActualSignedRawField.raw D (r n) p (J (r n)) w'
 let fT:=fun (z:S × (I→Fin 4→ℝ))=>(B z.1,fun i=>constructedMatrix π X hX hm p z (w' i))
 have mN(n):Measurable (fN n):=Vu.DefectActualSignedRawField.mraw D _ _ _ (hJ _) _
 have hB:Measurable B:=(PresentedState.measurable_scalar.comp hX).prodMk hJlim
 have mT:Measurable fT:=(hB.comp measurable_fst).prodMk (measurable_pi_lambda _ (fun i=>measurable_constructedMatrix π X hX hm p _))
 have hraw:WeakLawConverges (fun n=>(Pn n).map (fN n)) (Q.map fT):=Vu.DefectActualSignedRawField.actual hd N hn hi J hJ K hK r hr leaf w' π X hX hm Jlim hJlim hbase
 have hf(n):coords w' ∘ fN n=fun z=>(J (r n) z.1,finitePairedValues (fun i=>(w i).val) (1/((R:ℝ)+1)) (D.rawCoordinateExtension (r n) 0 p.scale 0 z)):=by
   funext z;refine Prod.ext (by rfl) ?_;funext t j
   simp only [Function.comp_apply,finitePairedValues,←pairedSpectral_val w R t]
   cases j with
   | inl a=>cases a;change anchoredNevanlinna (D.microscopicCountingState (r n) z.1 0 p.scale 0) (w' t).val=_;rw [D.microscopicCountingState_scalar _ _ _ _ _ p.scale_pos];exact (D.rawCoordinateExtension_scalar _ _ _ _ _ _ p.scale_pos _).symm
   | inr ij=>exact (D.rawCoordinateExtension_matrix (r n) z.1 z.2 0 p.scale 0 p.scale_pos _ ij.1 ij.2).symm
 have ht:coords w' ∘ fT=fun z=>(Jlim z.1,finitePairedValues (fun i=>(w i).val) (1/((R:ℝ)+1)) (Z π X hX hm p z)):=by
   funext z;refine Prod.ext (by rfl) ?_;funext t j
   simp only [Function.comp_apply,finitePairedValues,←pairedSpectral_val w R t,Z,(pairedSpectral w R t).property,↓reduceDIte];rfl
 have hh:=weakLaw_map _ _ hraw (coords w') (ccoords w')
 simpa only [Measure.map_map (ccoords w').measurable (mN _),Measure.map_map (ccoords w').measurable mT,hf,ht] using hh
#print axioms actual
end Vu.DefectActualSignedPairedValues
