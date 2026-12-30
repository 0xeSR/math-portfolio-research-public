import R141UniformActualThreshold
import R141WetDivergence
namespace R141AutomaticWetCLT
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualScaleCount R141ScaleLocalization R141CapCutVolume R141ActualFlatBudgets R141ActualFixedCLT R141UniformFixedRates R141FixedRateConstants R141ActualFlatIntegrals R141FlattenScaleNet R141PoissonMarked R141QuantizedMarks R141AdmissibleCoupling R141Wasserstein R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141IntegratedPoissonCLT R141NormalizedMultiScaleIntegrals R141CapSupport R141PolarMain R141LocalVolumeVariance R141SignatureHullNormal R141StandardizedHullLimit R141ContinuousHullNormal R141UniformRateAlgebra R141FlatFixedGrowth R141ActualSignatureMesh R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141FiniteHullSeparation R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonCovariance R141MarkedEmptiness R141CapSignatureQuantization R141UniformCapVarianceV2 R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence R141ActualIntegratedFixedCLT R141ActualModelFixedCLT R141KolmogorovBridge R141UniformActualThreshold R141ElementaryWetDivergence R141WetSliceLower R141WetDyadicBands R141WetDivergence R141CutoffSliceBoundedness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
set_option maxHeartbeats 4000000 in
theorem uniform_actual_fixed_hull_cdf_auto_wet (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(eps:K)(he:0<eps):
 ∃N:Nat,32≤N∧
 ∀ {A:Type}
 (M:AffineVolumeModel (d+1) K)(_L:LinearVolume M)
 (normal:A→V (K:=K) (d+1))(off:A→K)(_hAv:M.valid (Body normal off))
 (R C C':K)(_hR:0<R)(_hC:0≤C)(_hC':0≤C')(_hBox:Box R (Body normal off))
 (F:SliceVolumeModel (d+1) K R C)(_MF:SliceAgreement M R C F)
 (S:SliceVolumeModel (d+1) K (R+((d+1:Nat):K)) C')(_MS:SliceAgreement M (R+((d+1:Nat):K)) C' S)
 (_hHullM:∀k (ys:Fin k→{x:V (K:=K) (d+1) // Body normal off x}),M.valid (Hull (TupleSet (fun i=>(ys i).val))))
 (Pmark:Expectation {x:V (K:=K) (d+1) // Body normal off x} K)
 (_hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B x.val)))
 (_hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B x.val))=M.vol B)
 (_x0:{x:V (K:=K) (d+1) // Body normal off x})
 (_hBall:∀eps (c:{x:V (K:=K) (d+1) // Body normal off x}),Pmark.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (Nsample:Nat)(t VN:K)(_ht:0<t)(_hLT:(Nsample:K)*t=1)(_hN:N≤Nsample)
 (_hVolBody:M.vol (Body normal off)=1)
 (_DWhole:VolumeCentroid M (Body normal off))
 (_hWet:M.valid (Wet M (Body normal off) t))(_hWetVol:t*VN=M.vol (Wet M (Body normal off) t))
 (Mlower:AffineVolumeModel d K)(_HF:HorizontalVolume Mlower M)(_HU:HorizontalUpperVolume Mlower M)
 (Fs:SliceVolumeModel d K R C)(_MFs:SliceAgreement Mlower R C Fs)
 (_hFlat:∀B,M.valid B→(∃a,∀x,B x→x 0=a)→M.vol B=0)
 (_hSymWet:∀s,M.valid (symmetrySmall M (Body normal off) s))
 (_hSliceSym:∀z s,Mlower.valid (symmetrySmall Mlower (Section (Body normal off) z) s))
 (_hTrim:∀s,0<s→∃B,M.valid B∧M.vol B=M.vol (symmetrySmall M (Body normal off) s)∧∀x,B x→symmetrySmall M (Body normal off) s x∧0<symmetricVolumeAt M (Body normal off) x)
 (_hPolar:∀x,Body normal off x→0<symmetricVolumeAt M (Body normal off) x→Nonempty (PolarBodyData M normal (shiftOffsets normal off x)))
 (_model:ActualMomentModel sup M normal off (pullbackVolume Pmark (fun x=>x.val)))
 (_hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (_hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D))))
 (_pClosure:∀f:(V (K:=K) (d+1)→K),(pullbackVolume Pmark (fun x=>x.val)).valid f→(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup (d+1) (f x)))
 (_hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (_hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 (Pgauss:TailIntegral K)
 (_hk:∀w,0≤w→Pgauss.valid (kernel sup w))(_htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (_hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(_httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (_hhp:∀h,LipschitzOne h→Pgauss.valid (fun t=>h t*rho sup t))(_hhm:∀h,LipschitzOne h→Pgauss.valid (fun t=>h (-t)*rho sup t))
 (_Qgauss:∀h,LipschitzOne h→TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (_hv:∀h,LipschitzOne h→∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (_hAdmH:∀h,LipschitzOne h→∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))
 (Qseq:Expectation (Nat→{x:V (K:=K) (d+1) // Body normal off x}) K)
 (_Law:HullCylinderLaw Pmark Qseq (fun _k ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (_hAdmGrowth:∀r k,tupleAdmissible Pmark (k+r) (growthSquare (fun k (ys:Fin k→{x:V (K:=K) (d+1) // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))) r k))
 (_I:HalfLineIntervals Pgauss)(_hGCDF:∀z,NormalValid sup Pgauss (cdfIndicator z))
 (_hCDF:∀z mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>cdfIndicator z (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu)))),
 let G:=fun k (ys:Fin k→{x:V (K:=K) (d+1) // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=familyAlpha sup (d+1)
 let C2:=familyVarUpper sup (d+1)
 let var:=tupleVar Pmark G Nsample
 let sig:=posRoot sup 2 var
 (α*α*t*t*VN≤4*var∧var≤4*C2*C2*t*t*VN)∧
 ∀z,Bound eps (tupleAverage Pmark Nsample (fun ys=>cdfIndicator z (sig⁻¹*(G Nsample ys-tupleMean Pmark G Nsample)))-gaussianCDF sup Pgauss z):=by
 obtain ⟨N,V0,hN,hV0,base⟩:=uniform_actual_fixed_hull_cdf sup (d+1) (by omega) eps he
 obtain ⟨J,n0,hJ,hτ⟩:=wet_ratio_sample_threshold sup d V0
 refine ⟨max N n0,by omega,?_⟩
 intro A M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall Nsample t VN ht hLT hNS hVolBody DWhole hWet hWetVol Mlower HF HU Fs MFs hFlat hSymWet hSliceSym hTrim hPolar model hCent hSym pClosure hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth I hGCDF hCDF
 have hL:=actual_wet_ratio_lower sup hd Mlower M L HF HU normal off hAv R C hR hC hBox hVolBody Fs MFs hFlat hSymWet hSliceSym hTrim hPolar t VN ht J (hτ Nsample (by omega) t ht hLT) hWet hWetVol
 exact base M L normal off hAv R C C' (Std.le_of_lt hR) hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall Nsample t VN ht hLT (by omega) (Std.le_trans hJ hL) hVolBody DWhole hWet hWetVol model hCent hSym pClosure hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth I hGCDF hCDF
end R141AutomaticWetCLT
#print axioms R141AutomaticWetCLT.uniform_actual_fixed_hull_cdf_auto_wet
