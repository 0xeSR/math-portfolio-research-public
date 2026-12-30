import R141ActualModelFixedCLT
import R141KolmogorovBridge
namespace R141UniformActualThreshold
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualScaleCount R141ScaleLocalization R141CapCutVolume R141ActualFlatBudgets R141ActualFixedCLT R141UniformFixedRates R141FixedRateConstants R141ActualFlatIntegrals R141FlattenScaleNet R141PoissonMarked R141QuantizedMarks R141AdmissibleCoupling R141Wasserstein R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141IntegratedPoissonCLT R141NormalizedMultiScaleIntegrals R141CapSupport R141PolarMain R141LocalVolumeVariance R141SignatureHullNormal R141StandardizedHullLimit R141ContinuousHullNormal R141UniformRateAlgebra R141FlatFixedGrowth R141ActualSignatureMesh R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141FiniteHullSeparation R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonCovariance R141MarkedEmptiness R141CapSignatureQuantization R141UniformCapVarianceV2 R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence R141ActualIntegratedFixedCLT R141ActualModelFixedCLT R141KolmogorovBridge
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def familyRateCoeff (sup:SupExists (K:=K))(d:Nat):K:=
 let α:=familyAlpha sup d
 let q:=97^d
 let c:=testMassConstant (K:=K) d
 let C:=bigMassConstant (K:=K) d
 let H:=familyCount sup d
 let M2:=familySecond sup d
 let Mp:=familyHigher sup d
 10*(5*budgetRow sup d q c C H M2 Mp*α⁻¹*α⁻¹+budgetP sup d q c C H Mp*pPow sup d α⁻¹)
theorem family_rate_factor (sup:SupExists (K:=K))(d:Nat)(V:K):
 familyRate sup d V=familyRateCoeff sup d*(posRoot sup (2*(2*denom d+1)) V)⁻¹:=rfl
theorem family_rate_small (sup:SupExists (K:=K))(d:Nat)(eps:K)(he:0<eps):
 ∃V0:K,1≤V0∧∀V, V0≤V→familyRate sup d V≤eps/2:=by
 let C:=familyRateCoeff sup d
 let q:=2*(2*denom d+1)
 let η:=eps/(2*(mag C+1))
 have hC0:0≤mag C:=mag_nonneg _
 have hC:C≤mag C:=(mag_bound C).2
 have hDen:0<2*(mag C+1):=by grind
 have hη:0<η:=by unfold η;rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hDen)
 let V0:=1+power η⁻¹ q
 have hV:1≤V0:=by unfold V0;have h:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr hη) q;grind
 refine ⟨V0,hV,?_⟩
 intro V h
 have hR:=reciprocal_root_threshold sup q (by unfold q;omega) V η hη (by unfold V0 at h;grind)
 have hr:0<posRoot sup q V:=(root_spec sup q (by unfold q;omega) _ (by grind)).1
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hC (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hr))
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hR hC0
 have h3:mag C*η≤eps/2:=by
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right (show mag C≤mag C+1 by grind) (show 0≤η by grind)
   have he:(mag C+1)*η=eps/2:=by unfold η;grind
   rwa[he] at h4
 rw[family_rate_factor]
 exact Std.le_trans h1 (Std.le_trans h2 h3)
theorem family_uniform_thresholds (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(eps:K)(he:0<eps):
 ∃N:Nat,∃V0:K,32≤N∧1≤V0∧∀n:Nat,N≤n→∀t VN:K,0<t→(n:K)*t=1→V0≤VN→
 t*VN≤wetUpperConstant sup d*posRoot sup d t→
 4*normalizedErrorBound sup n t VN (familyA sup d) (familyB sup d)≤familyAlpha sup d*familyAlpha sup d∧
 familyRate sup d VN+2*posRoot sup 2 (normalizedErrorBound sup n t VN (familyA sup d) (familyB sup d))*(familyAlpha sup d)⁻¹≤eps:=by
 let α:=familyAlpha sup d
 have hκ:0<familyKappa (K:=K) d:=Field.IsOrdered.inv_pos_iff.mpr (cap_constants (K:=K) d).1
 have hα:0<α:=(capAlpha_pos_sq sup d (familyKappa d) hd hκ).1
 let r:=α*eps/(4*(1+eps))
 have hDen:0<4*(1+eps):=by grind
 have hr:0<r:=by unfold r;rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos (OrderedRing.mul_pos hα he) (Field.IsOrdered.inv_pos_iff.mpr hDen)
 have hrα:r≤α/4:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show eps≤1+eps by grind) (show 0≤α by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hDen))
   have hE:α*(1+eps)*(4*(1+eps))⁻¹=α/4:=by
     have hN:1+eps≠0:=by grind
     rw[Field.inv_mul]
     grind
   rw[hE] at h2
   unfold r
   rw[Field.div_eq_mul_inv]
   exact h2
 have hrE:2*r*α⁻¹≤eps/2:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤1+eps by grind) (show 0≤eps by grind)
   unfold r
   have he:2*(α*eps/(4*(1+eps)))*α⁻¹=eps/(2*(1+eps)):=by grind
   rw[he]
   have hi:=inverse_order (2:K) (2*(1+eps)) (by grind) (by grind)
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hi (show 0≤eps by grind)
   grind
 have hrr:0<r*r:=OrderedRing.mul_pos hr hr
 have hUpper:=wet_upper_constant_pos sup d hd
 obtain ⟨N,hN,hBound⟩:=uniform_normalized_error_small sup d hd (familyA sup d) (familyB sup d) (wetUpperConstant sup d) (r*r) (Std.le_of_lt hUpper) hrr
 obtain ⟨V0,hV0,hRate⟩:=family_rate_small sup d eps he
 refine ⟨N,V0,hN,hV0,?_⟩
 intro n hn t VN ht hLT hVN hWet
 have hVN1:1≤VN:=Std.le_trans hV0 hVN
 have hE:=hBound n hn t VN ht hLT hVN1 hWet
 let E:=normalizedErrorBound sup n t VN (familyA sup d) (familyB sup d)
 have h0:0≤E:=normalized_error_nonneg sup n (by omega) t VN _ _ ht hVN1
 have hR:posRoot sup 2 E≤r:=by
   have h:=root_mono_nonneg sup 2 (by omega) E (r*r) h0 hE
   have he:power r 2=r*r:=power_two_same r
   rw[←he,root_eq sup 2 (by omega) _ _ hr rfl] at h
   exact h
 have hSq:r*r≤(α/4)*(α/4):=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hrα (Std.le_of_lt hr)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hrα (show 0≤α/4 by grind)
   grind
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans hE hSq) (show 0≤(4:K) by grind)
 have hTerm:=OrderedRing.mul_le_mul_of_nonneg_right hR (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hα))
 have hTerm2:=OrderedRing.mul_le_mul_of_nonneg_left hTerm (show 0≤(2:K) by grind)
 have hRate2:=hRate VN hVN
 change 4*E≤α*α∧familyRate sup d VN+2*posRoot sup 2 E*α⁻¹≤eps
 exact ⟨by grind,by grind⟩
set_option maxHeartbeats 3000000 in
theorem uniform_actual_fixed_hull_cdf (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(eps:K)(he:0<eps):
 ∃N:Nat,∃V0:K,32≤N∧1≤V0∧
 ∀ {A:Type}
 (M:AffineVolumeModel d K)(_L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(_hAv:M.valid (Body normal off))
 (R C C':K)(_hR:0≤R)(_hC:0≤C)(_hC':0≤C')(_hBox:Box R (Body normal off))
 (F:SliceVolumeModel d K R C)(_MF:SliceAgreement M R C F)
 (S:SliceVolumeModel d K (R+(d:K)) C')(_MS:SliceAgreement M (R+(d:K)) C' S)
 (_hHullM:∀k (ys:Fin k→{x:V (K:=K) d // Body normal off x}),M.valid (Hull (TupleSet (fun i=>(ys i).val))))
 (Pmark:Expectation {x:V (K:=K) d // Body normal off x} K)
 (_hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B x.val)))
 (_hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B x.val))=M.vol B)
 (_x0:{x:V (K:=K) d // Body normal off x})
 (_hBall:∀eps (c:{x:V (K:=K) d // Body normal off x}),Pmark.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (Nsample:Nat)(t VN:K)(_ht:0<t)(_hLT:(Nsample:K)*t=1)(_hN:N≤Nsample)(_hVN0:V0≤VN)
 (_hVolBody:M.vol (Body normal off)=1)
 (_DWhole:VolumeCentroid M (Body normal off))
 (_hWet:M.valid (Wet M (Body normal off) t))(_hWetVol:t*VN=M.vol (Wet M (Body normal off) t))
 (_model:ActualMomentModel sup M normal off (pullbackVolume Pmark (fun x=>x.val)))
 (_hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (_hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D))))
 (_pClosure:∀f:(V (K:=K) d→K),(pullbackVolume Pmark (fun x=>x.val)).valid f→(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (f x)))
 (_hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (_hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 (Pgauss:TailIntegral K)
 (_hk:∀w,0≤w→Pgauss.valid (kernel sup w))(_htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (_hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(_httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (_hhp:∀h,LipschitzOne h→Pgauss.valid (fun t=>h t*rho sup t))(_hhm:∀h,LipschitzOne h→Pgauss.valid (fun t=>h (-t)*rho sup t))
 (_Qgauss:∀h,LipschitzOne h→TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (_hv:∀h,LipschitzOne h→∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (_hAdmH:∀h,LipschitzOne h→∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))
 (Qseq:Expectation (Nat→{x:V (K:=K) d // Body normal off x}) K)
 (_Law:HullCylinderLaw Pmark Qseq (fun _k ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (_hAdmGrowth:∀r k,tupleAdmissible Pmark (k+r) (growthSquare (fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))) r k))
 (_I:HalfLineIntervals Pgauss)(_hGCDF:∀z,NormalValid sup Pgauss (cdfIndicator z))
 (_hCDF:∀z mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>cdfIndicator z (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu)))),
 let G:=fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=familyAlpha sup d
 let C2:=familyVarUpper sup d
 let var:=tupleVar Pmark G Nsample
 let sig:=posRoot sup 2 var
 (α*α*t*t*VN≤4*var∧var≤4*C2*C2*t*t*VN)∧
 ∀z,Bound eps (tupleAverage Pmark Nsample (fun ys=>cdfIndicator z (sig⁻¹*(G Nsample ys-tupleMean Pmark G Nsample)))-gaussianCDF sup Pgauss z):=by
 let err:=eps*eps/4
 have hErr:0<err:=by unfold err;rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos (OrderedRing.mul_pos he he) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 obtain ⟨N,V0,hN,hV0,hThreshold⟩:=family_uniform_thresholds sup d hd err hErr
 refine ⟨N,V0,hN,hV0,?_⟩
 intro A M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall Nsample t VN ht hLT hNS hVN0 hVolBody DWhole hWet hWetVol model hCent hSym pClosure hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth I hGCDF hCDF
 dsimp only
 have hVN:1≤VN:=Std.le_trans hV0 hVN0
 have hWetUp:t*VN≤wetUpperConstant sup d*posRoot sup d t:=by
   cases d with
   |zero=>omega
   |succ d=>exact actual_wet_root_upper sup M normal off hAv DWhole hVolBody t VN ht hVN hWet hWetVol
 have H:=hThreshold Nsample hNS t VN ht hLT hVN0 hWetUp
 have h32:32≤Nsample:=by omega
 have hResult:=fixed_clt_from_actual_model sup hd M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall
   Nsample t VN ht hLT hVN hVolBody hWet hWetVol model hCent hSym pClosure hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth H.1 h32
 dsimp only at hResult
 refine ⟨hResult.1,?_⟩
 intro z
 let G:=fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=familyAlpha sup d
 let var:=tupleVar Pmark G Nsample
 let sig:=posRoot sup 2 var
 let Z:=fun ys:Fin Nsample→{x:V (K:=K) d // Body normal off x}=>sig⁻¹*(G Nsample ys-tupleMean Pmark G Nsample)
 have hα:0<α:=(capAlpha_pos_sq sup d (familyKappa d) hd (Field.IsOrdered.inv_pos_iff.mpr (cap_constants (K:=K) d).1)).1
 have hVar0:0<var:=by
   have hP:0<α*α*t*t*VN:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hα hα) ht) ht) (by grind)
   have hB:=hResult.1.1
   change α*α*t*t*VN≤4*var at hB
   grind
 have hSig:0<sig:=(root_spec sup 2 (by omega) var hVar0).1
 have hA:1≤Pgauss.I (rho sup):=(gaussian_base_moments sup Pgauss (hk 0 (by grind)) (htk 0 (by grind)) httk).2.2.1
 have hGTest:∀h,LipschitzOne h→NormalValid sup Pgauss h:=fun h hp=>⟨hhp h hp,hhm h hp⟩
 have hNormal:∀h,LipschitzOne h→Bound err (tupleAverage Pmark Nsample (fun ys=>h (Z ys))-normalMean sup Pgauss h):=fun h hp=>rate_bound_mono _ _ _ H.2 (hResult.2 h hp)
 have hCDFBound:=actual_tuple_kolmogorov_bound sup Pmark Nsample Z Pgauss I hA hGCDF hGTest
   (fun z=>hCDF z (tupleMean Pmark G Nsample) sig hSig Nsample)
   (fun h hp=>hAdmH h hp (tupleMean Pmark G Nsample) sig hSig Nsample)
   err hNormal (eps/2) (by grind) z
 have hEq:err*(eps/2)⁻¹+eps/2=eps:=by
   unfold err
   have hN:eps≠0:=by grind
   grind
 rw[hEq] at hCDFBound
 exact hCDFBound
end R141UniformActualThreshold
#print axioms R141UniformActualThreshold.uniform_actual_fixed_hull_cdf

