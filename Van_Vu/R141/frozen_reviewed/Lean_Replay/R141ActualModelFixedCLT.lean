import R141ActualIntegratedFixedCLT
namespace R141ActualModelFixedCLT
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualScaleCount R141ScaleLocalization R141CapCutVolume R141ActualFlatBudgets R141ActualFixedCLT R141UniformFixedRates R141FixedRateConstants R141ActualFlatIntegrals R141FlattenScaleNet R141PoissonMarked R141QuantizedMarks R141AdmissibleCoupling R141Wasserstein R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141IntegratedPoissonCLT R141NormalizedMultiScaleIntegrals R141CapSupport R141PolarMain R141LocalVolumeVariance R141SignatureHullNormal R141StandardizedHullLimit R141ContinuousHullNormal R141UniformRateAlgebra R141FlatFixedGrowth R141ActualSignatureMesh R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141FiniteHullSeparation R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonCovariance R141MarkedEmptiness R141CapSignatureQuantization R141UniformCapVarianceV2 R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence
open R141ActualIntegratedFixedCLT
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem top_dyadic_level (sup:SupExists (K:=K))(t:K)(ht:0<t)(ht2:t≤1/2):
 ∃J:Nat,1/4≤t*power (2:K) J∧t*power (2:K) J≤1/2:=by
 obtain ⟨J,hl,hu⟩:=geometric_bin sup ((2:K)⁻¹) (2*t) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) (OrderedRing.mul_pos (by grind) ht) (by grind)
 have hp:0<power (2:K) J:=power_positive _ (by grind) _
 have hN:power (2:K) J≠0:=by grind
 have hP:=OrderedRing.mul_lt_mul_of_pos_right hl hp
 have hQ:=OrderedRing.mul_le_mul_of_nonneg_right hu (Std.le_of_lt hp)
 rw[R141PositiveRoots.power_inverse (2:K) (by grind)] at hP hQ
 have hPow:power (2:K) (J+1)=2*power (2:K) J:=rfl
 rw[hPow,Field.inv_mul] at hP
 have he2:(power (2:K) J)⁻¹*power (2:K) J=1:=by grind
 rw[he2] at hQ
 have hP':(2:K)⁻¹<2*t*power (2:K) J:=by grind
 exact ⟨J,by grind,by grind⟩
theorem sample_scale_bounds (n:Nat)(t:K)(hn:32≤n)(ht:0<t)(hLT:(n:K)*t=1):
 1≤(n:K)∧t≤1/2∧t≤1:=by
 have hnK:=nat_le (K:=K) hn
 have h32:((32:Nat):K)=32:=by grind
 rw[h32] at hnK
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hnK (Std.le_of_lt ht)
 grind
set_option maxHeartbeats 3000000 in
theorem fixed_clt_from_actual_model (sup:SupExists (K:=K)){A:Type}{d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (R C C':K)(hR:0≤R)(hC:0≤C)(hC':0≤C')(hBox:Box R (Body normal off))
 (F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (S:SliceVolumeModel d K (R+(d:K)) C')(MS:SliceAgreement M (R+(d:K)) C' S)
 (hHullM:∀k (ys:Fin k→{x:V (K:=K) d // Body normal off x}),M.valid (Hull (TupleSet (fun i=>(ys i).val))))
 (Pmark:Expectation {x:V (K:=K) d // Body normal off x} K)
 (hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B x.val)))
 (hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B x.val))=M.vol B)
 (x0:{x:V (K:=K) d // Body normal off x})
 (hBall:∀eps (c:{x:V (K:=K) d // Body normal off x}),Pmark.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (Nsample:Nat)(t VN:K)(ht:0<t)(hLT:(Nsample:K)*t=1)(hVN:1≤VN)
 (hVolBody:M.vol (Body normal off)=1)
 (hWet:M.valid (Wet M (Body normal off) t))(hWetVol:t*VN=M.vol (Wet M (Body normal off) t))
 (model:ActualMomentModel sup M normal off (pullbackVolume Pmark (fun x=>x.val)))
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D))))
 (pClosure:∀f:(V (K:=K) d→K),(pullbackVolume Pmark (fun x=>x.val)).valid f→(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (f x)))
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 (Pgauss:TailIntegral K)
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:∀h,LipschitzOne h→Pgauss.valid (fun t=>h t*rho sup t))(hhm:∀h,LipschitzOne h→Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Qgauss:∀h,LipschitzOne h→TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀h,LipschitzOne h→∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (hAdmH:∀h,LipschitzOne h→∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))
 (Qseq:Expectation (Nat→{x:V (K:=K) d // Body normal off x}) K)
 (Law:HullCylinderLaw Pmark Qseq (fun _k ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (hAdmGrowth:∀r k,tupleAdmissible Pmark (k+r) (growthSquare (fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))) r k))
 (hSmall:4*normalizedErrorBound sup Nsample t VN (familyA sup d) (familyB sup d)≤familyAlpha sup d*familyAlpha sup d)
 (h32:32≤Nsample):
 let G:=fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=familyAlpha sup d
 let C2:=familyVarUpper sup d
 let var:=tupleVar Pmark G Nsample
 let sig:=posRoot sup 2 var
 (α*α*t*t*VN≤4*var∧var≤4*C2*C2*t*t*VN)∧
 ∀h,LipschitzOne h→Bound (familyRate sup d VN+2*posRoot sup 2 (normalizedErrorBound sup Nsample t VN (familyA sup d) (familyB sup d))*α⁻¹)
    (tupleAverage Pmark Nsample (fun ys=>h (sig⁻¹*(G Nsample ys-tupleMean Pmark G Nsample)))-normalMean sup Pgauss h):=by
 dsimp only
 cases d with
 |zero=>omega
 |succ d=>
   let n:=d+1
   let lam:K:=(Nsample:K)
   have hSc:=sample_scale_bounds Nsample t h32 ht hLT
   have hLam:1≤lam:=hSc.1
   obtain ⟨J,hTopL,hTopU⟩:=top_dyadic_level sup t ht hSc.2.1
   have hTop:scaleHeight t J<M.vol (Body normal off):=by rw[hVolBody];change t*power (2:K) J<1;grind
   have htA:t<M.vol (Body normal off):=by rw[hVolBody];grind
   have hSub:∀x,Wet M (Body normal off) t x→Body normal off x:=by intro x hx;obtain ⟨u,a,hx,_⟩:=hx;exact hx.1
   have hWetB:=M.mono _ _ hWet hAv hSub
   rw[hVolBody,←hWetVol] at hWetB
   have hVU:VN≤lam:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hWetB (show 0≤lam by grind)
     change lam*(t*VN)≤lam*1 at hh
     rw[←Semiring.mul_assoc,hLT,Semiring.one_mul,Semiring.mul_one] at hh
     exact hh
   let P:=pullbackVolume Pmark (fun x=>x.val)
   have hAgree:∀B,M.valid B→(∀x,B x→Body normal off x)→P.valid (indicator B)∧vol P B=M.vol B:=by
     intro B hB hS
     exact ⟨pullback_valid_indicator Pmark (fun x=>x.val) B (hMarkValid _ hB),by unfold P;rw[pullback_vol];exact hMarkVol _ hB hS⟩
   let data:=Classical.choice (actual_flat_budget sup M normal off hAv R C hR hC hBox F MF P model hAgree x0.val x0.property t lam VN ht hLam hLT hVN hTop hWet hWetVol hCent hSym)
   exact fixed_clt_with_actual_budget sup hd M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall
     Nsample t lam rfl ht hLam hLT htA hTop VN hVN hVU hSc.2.2 hTopL hTopU data pClosure
     hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth hSmall h32

end R141ActualModelFixedCLT
#print axioms R141ActualModelFixedCLT.fixed_clt_from_actual_model

