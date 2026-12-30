import R141ActualFlatBudgets
import R141UniformFixedRates
namespace R141ActualIntegratedFixedCLT
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualScaleCount R141ScaleLocalization R141CapCutVolume R141ActualFlatBudgets R141ActualFixedCLT R141UniformFixedRates R141FixedRateConstants R141ActualFlatIntegrals R141FlattenScaleNet R141PoissonMarked R141QuantizedMarks R141AdmissibleCoupling R141Wasserstein R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141IntegratedPoissonCLT R141NormalizedMultiScaleIntegrals R141CapSupport R141PolarMain R141LocalVolumeVariance R141SignatureHullNormal R141StandardizedHullLimit R141ContinuousHullNormal R141UniformRateAlgebra R141FlatFixedGrowth R141ActualSignatureMesh R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141FiniteHullSeparation R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonCovariance R141MarkedEmptiness R141CapSignatureQuantization R141UniformCapVarianceV2 R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def familyA (sup:SupExists (K:=K))(d:Nat):K:=budgetSecond (97^d) (testMassConstant (K:=K) d/2) (bigMassConstant (K:=K) d) (familyCount sup d) (familySecond sup d)
noncomputable def familyB (sup:SupExists (K:=K))(d:Nat):K:=budgetFirst (97^d) (testMassConstant (K:=K) d/2) (bigMassConstant (K:=K) d) (familyCount sup d)
noncomputable def familyAlpha (sup:SupExists (K:=K))(d:Nat):K:=capAlpha sup d (familyKappa (K:=K) d)
noncomputable def familyVarUpper (sup:SupExists (K:=K))(d:Nat):K:=budgetSecond (97^d) (testMassConstant (K:=K) d) (bigMassConstant (K:=K) d) (familyCount sup d) (familySecond sup d)
noncomputable def familyRate (sup:SupExists (K:=K))(d:Nat)(VN:K):K:=poissonRate sup d (97^d) (testMassConstant (K:=K) d) (bigMassConstant (K:=K) d) (familyCount sup d) (familySecond sup d) (familyHigher sup d) (familyKappa (K:=K) d) VN
theorem add_bound (x y z:K)(h:y≤z):x+y≤x+z:=by grind
set_option maxHeartbeats 3000000 in
theorem fixed_clt_with_actual_budget (sup:SupExists (K:=K)){A:Type}{d J:Nat}(hd:0<d)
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
 (Nsample:Nat)(t lam:K)(hLamN:lam=(Nsample:K))(ht:0<t)(hLam:1≤lam)(hLT:lam*t=1)(htA:t<M.vol (Body normal off))(hTop:scaleHeight t J<M.vol (Body normal off))
 (VN:K)(hVN:1≤VN)(hVU:VN≤lam)(ht1:t≤1)(hTopL:1/4≤t*power (2:K) J)(hTopU:t*power (2:K) J≤1/2)
 (data:ActualFlatBudget sup M normal off (pullbackVolume Pmark (fun x=>x.val)) t lam VN J)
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
 let P:=pullbackVolume Pmark (fun x=>x.val)
 let q:=data.q
 let c:=testMassConstant (K:=K) d
 let CB:=bigMassConstant (K:=K) d
 let H:=familyCount sup d
 let M2:=familySecond sup d
 let Mp:=familyHigher sup d
 let κ:=familyKappa (K:=K) d
 let α:=familyAlpha sup d
 have hc:0<c:=(cap_constants (K:=K) d).2.1
 have hCB:0≤CB:=Std.le_of_lt (cap_constants (K:=K) d).1
 have hκ:0<κ:=Field.IsOrdered.inv_pos_iff.mpr (cap_constants (K:=K) d).1
 have hMM:=family_moment_constants_nonneg sup d hd
 have hH:0<H:=by unfold H familyCount;have h:=hMM.1;grind
 have hα:0<α:=(capAlpha_pos_sq sup d κ hd hκ).1
 have hLTN:(Nsample:K)*t=1:=by rw[←hLamN];exact hLT
 have hD:∀i j,P.valid (indicator (data.Dflat i j)):=fun i j=>pullback_valid_indicator Pmark (fun x=>x.val) _ (hMarkValid _ (data.D_valid i j))
 have hSum:∀θ:Fin (J+1)→K,P.valid (fun x=>pPow sup d (sumV (fun i=>θ i*countSet (data.Dflat i) x))) :=by
   intro θ
   apply pClosure
   apply finite_sum_valid P.toDomain
   intro i
   exact P.scale _ _ (finite_sum_valid P.toDomain _ (hD i))
 have hFirst:∀c:K,P.valid (fun x=>pPow sup d (flatFirst sup P c data.m data.Dflat data.test x)):=by
   intro c
   apply pClosure
   unfold flatFirst
   have hF:∀i,P.valid (indicator (entries data.m data.Dflat data.test i).D):=by
     intro i
     obtain ⟨j,k,h⟩:=flatten_all data.m (fun j k=>PerLevelEntry.mk j.val (data.Dflat j k) (data.test j k)) i
     have he:entries data.m data.Dflat data.test i=⟨j.val,data.Dflat j k,data.test j k⟩:=h
     rw[he]
     exact hD j k
   exact (cap_budget_row_valid P (fun i=>(entries data.m data.Dflat data.test i).D) hF (flatWeights sup c data.m data.Dflat data.test) (flatTop sup data.q c data.m)).1
 have hE:=normalized_error_threshold sup Nsample h32 t VN (familyA sup d) (familyB sup d) α ht hLTN hVN hα hSmall
 dsimp only at hE
 have hq:data.q=97^d:=data.q_eq
 have hSmall':4*fixedErrorSq sup Nsample
    (budgetSecond data.q (c/2) CB H M2*budgetSecond data.q (c/2) CB H M2*t*t*t*VN)
    ((budgetFirst data.q (c/2) CB H*t*t*VN)*(budgetFirst data.q (c/2) CB H*t*t*VN))≤capAlpha sup d κ*capAlpha sup d κ*t*t*VN:=by
   rw[hq]
   exact hE.1
 let i0:Fin d:=⟨0,hd⟩
 have hw:=actual_fixed_hull_uniform_normal_test sup hd data.n_pos M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall Nsample t lam hLamN ht hLam hLT htA hTop
   data.m data.Dflat data.test data.cover i0 data.D_valid data.test_valid data.test_sub data.q_pos c VN CB H M2 Mp κ hc hVN hVU hCB hH hMM.1 hMM.2 hκ data.n_lower ht1 hTopL hTopU
   data.count data.test_mass data.mass data.moment2 data.momentP data.p_valid (hSum _) (hFirst _) (hSum _) (hFirst _)
   data.u data.a data.nonzero data.cap_mass data.cent data.eta data.eta_pos data.inner data.disjoint
   hAdm1 hAdm2 Pgauss hk htk hl httk hhp hhm Qgauss hv hAdmH Qseq Law hAdmGrowth hSmall'
 dsimp only at hw
 rw[hq] at hw
 refine ⟨hw.1,?_⟩
 intro h hLip
 have H:=hw.2 h hLip
 have hE2:=hE.2
 apply rate_bound_mono _ _ _ (add_bound _ _ _ hE2) H

end R141ActualIntegratedFixedCLT
#print axioms R141ActualIntegratedFixedCLT.fixed_clt_with_actual_budget

