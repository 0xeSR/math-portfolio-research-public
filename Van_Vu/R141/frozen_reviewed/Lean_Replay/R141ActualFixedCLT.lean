
import R141SignatureHullNormal
import R141StandardizedHullLimit
import R141ContinuousHullNormal
import R141ActualFlatIntegrals
import R141UniformRateAlgebra
import R141IntegratedPoissonCLT
import R141FlatFixedGrowth
import R141ActualSignatureMesh
import R141FixedRateConstants
namespace R141ActualFixedCLT
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume R141ScaleLocalization R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141SignatureHullNormal R141StandardizedHullLimit R141RationalMoments R141PositiveRoots R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein SmartMatrixLimit SmartCompactSequence R141ActualFlatIntegrals R141FlattenScaleNet R141NormalizedMultiScaleIntegrals R141UniformRateAlgebra R141ContinuousHullNormal R141IntegratedPoissonCLT R141FlatFixedGrowth R141ActualSignatureMesh R141FixedRateConstants R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141AdmissibleCoupling R141Wasserstein R141LocalVolumeVariance R141PolarMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem lip_squared_to_bound (h:K→K)(hLip:LipschitzOne h):∀x y,Bound (mag (y-x)) (h y-h x):=by
 intro x y
 have hs:mag (h y-h x)*mag (h y-h x)≤mag (y-x)*mag (y-x):=by rw[mag_sq,mag_sq];exact hLip y x
 have hm:=nonneg_root_le _ _ (mag_nonneg _) (mag_nonneg _) hs
 exact bound_relax _ _ _ (mag_bound _) hm
theorem capAlpha_expand (sup:SupExists (K:=K))(d:Nat)(κ:K):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qp:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 capAlpha sup d κ=posRoot sup 2 (κ*(v*qp)*(v*qp)*c):=by
 dsimp [capAlpha,capLowerFactor]
 congr 1
 grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem capLower_expand (sup:SupExists (K:=K))(d:Nat)(N:Nat)(t:K):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qp:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 (N:K)*t*t*capLowerFactor sup d=(N:K)*t*t*(v*qp)*(v*qp)*c:=by dsimp[capLowerFactor];grind
theorem positive_growth_parameters (q:Nat)(c C H M2 t VN:K)(ht:0<t)(hVN:1≤VN):
 0≤budgetSecond q c C H M2*budgetSecond q c C H M2*t*t*t*VN∧
 0≤(budgetFirst q c C H*t*t*VN)*(budgetFirst q c C H*t*t*VN):=by
 exact ⟨OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq_nonneg _) (Std.le_of_lt ht)) (Std.le_of_lt ht)) (Std.le_of_lt ht)) (by grind),sq_nonneg _⟩
theorem cast_half (n r:Nat)(h:n≤2*r):(n:K)≤2*(r:K):=by
 have hh:=nat_le (K:=K) h
 grind
theorem actual_fixed_hull_uniform_normal_test (sup:SupExists (K:=K)){A:Type}{d n q J:Nat}(hd:0<d)(hn:0<n)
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
 (m:Fin (J+1)→Nat)(Dflat:(i:Fin (J+1))→Fin (m i)→V (K:=K) d→Prop)
 (test:(i:Fin (J+1))→Fin (m i)→Fin q→V (K:=K) d→Prop)
 (cover:∀j:Fin (J+1),∀u a,scaleHeight t j.val/2≤M.vol (Capped (Body normal off) u a)→M.vol (Capped (Body normal off) u a)≤scaleHeight t j.val→
   ∃i:Fin (m j),∃k:Fin q,(∀x,test j i k x→Capped (Body normal off) u a x)∧(∀x,Capped (Body normal off) u a x→Dflat j i x))
 (i0:Fin d)(hD:∀i j,M.valid (Dflat i j))(hTestValid:∀i j k,M.valid (test i j k))(hTestSub:∀i j k x,test i j k x→Body normal off x)
 (hq:0<q)(cRate VN CB H M2 Mp κ:K)(hcRate:0<cRate)(hVN:1≤VN)(hVU:VN≤lam)(hCB:0≤CB)(hH:0<H)(hM2:0≤M2)(hMp:0≤Mp)(hκ:0<κ)
 (hN:κ*VN≤(n:K))(ht1:t≤1)(hTopL:1/4≤t*power (2:K) J)(hTopU:t*power (2:K) J≤1/2)
 (hm:∀i,(m i:K)≤H*VN*power (2:K) i.val)
 (hTest:∀i j k,cRate*power (2:K) i.val≤M.vol (test i j k)*lam)
 (hVol:∀i j,vol (pullbackVolume Pmark (fun x=>x.val)) (Dflat i j)≤CB*t*power (2:K) i.val)
 (hMom2:∀i,(pullbackVolume Pmark (fun x=>x.val)).I (fun x=>countSet (K:=K) (Dflat i) x*countSet (Dflat i) x)≤M2*(m i:K)*t*power (2:K) i.val)
 (hMomP:∀i,(pullbackVolume Pmark (fun x=>x.val)).I (fun x=>pPow sup d (countSet (K:=K) (Dflat i) x))≤Mp*(m i:K)*t*power (2:K) i.val)
 (hpN:∀i,(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (countSet (K:=K) (Dflat i) x)))
 (hpSum:(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (sumV (fun i=>CB*(1+(q:K)*power (5/(cRate/4)) 5)*t*power ((2:K)⁻¹) (4*i.val)*countSet (Dflat i) x))))
 (hAp:(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (flatFirst sup (pullbackVolume Pmark (fun x=>x.val)) cRate m Dflat test x)))
 (hpSumHalf:(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (sumV (fun i=>CB*(1+(q:K)*power (5/((cRate/2)/4)) 5)*t*power ((2:K)⁻¹) (4*i.val)*countSet (Dflat i) x))))
 (hApHalf:(pullbackVolume Pmark (fun x=>x.val)).valid (fun x=>pPow sup d (flatFirst sup (pullbackVolume Pmark (fun x=>x.val)) (cRate/2) m Dflat test x)))
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(hu:∀i,∃j,u i j≠0)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (η:Fin n→K)(hη:∀i,0<η i)(hInner:∀i,ContainsBox (η i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x))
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
 (hSmall:4*fixedErrorSq sup Nsample
   (budgetSecond q (cRate/2) CB H M2*budgetSecond q (cRate/2) CB H M2*t*t*t*VN)
   ((budgetFirst q (cRate/2) CB H*t*t*VN)*(budgetFirst q (cRate/2) CB H*t*t*VN))
   ≤capAlpha sup d κ*capAlpha sup d κ*t*t*VN):
 let G:=fun k (ys:Fin k→{x:V (K:=K) d // Body normal off x})=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=capAlpha sup d κ
 let C2:=budgetSecond q cRate CB H M2
 let Dv:=budgetSecond q (cRate/2) CB H M2*budgetSecond q (cRate/2) CB H M2*t*t*t*VN
 let Bv:=(budgetFirst q (cRate/2) CB H*t*t*VN)*(budgetFirst q (cRate/2) CB H*t*t*VN)
 let δ:=posRoot sup 2 (fixedErrorSq sup Nsample Dv Bv)
 let var:=tupleVar Pmark G Nsample
 let sig:=posRoot sup 2 var
 (α*α*t*t*VN≤4*var∧var≤4*C2*C2*t*t*VN)∧
 ∀h,LipschitzOne h→Bound (poissonRate sup d q cRate CB H M2 Mp κ VN+2*δ*(α*t*posRoot sup 2 VN)⁻¹)
    (tupleAverage Pmark Nsample (fun ys=>h (sig⁻¹*(G Nsample ys-tupleMean Pmark G Nsample)))-normalMean sup Pgauss h):=by
 dsimp only
 classical
 let A0:=Body normal off
 let X:Type:={x:V (K:=K) d // A0 x}
 let embed:=fun x:X=>x.val
 let P:=pullbackVolume Pmark embed
 let G:=fun k (ys:Fin k→X)=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))
 let α:=capAlpha sup d κ
 let C2:=budgetSecond q cRate CB H M2
 let Dv:=budgetSecond q (cRate/2) CB H M2*budgetSecond q (cRate/2) CB H M2*t*t*t*VN
 let Bv:=(budgetFirst q (cRate/2) CB H*t*t*VN)*(budgetFirst q (cRate/2) CB H*t*t*VN)
 let Rv:=poissonRate sup d q cRate CB H M2 Mp κ VN
 have hCvx:Convex A0:=body_convex normal off
 have hAgree:∀B,M.valid B→(∀z,B z→A0 z)→P.valid (indicator B)∧vol P B=M.vol B:=by
   intro B hV hSub
   exact ⟨pullback_valid_indicator Pmark embed B (hMarkValid B hV),by unfold P;rw[pullback_vol];exact hMarkVol B hV hSub⟩
 have hPA:P.valid (indicator A0):=(hAgree _ hAv (fun _ h=>h)).1
 have hHull:∀S,Reach A0 S→P.valid (indicator (Hull S)):=by
   intro Q hQ
   obtain ⟨k,xs,hEq,hA⟩:=hQ
   let ys:Fin k→X:=fun i=>⟨xs i,hA i⟩
   have hEq':Q=TupleSet (fun i=>(ys i).val):=hEq
   rw[hEq']
   exact pullback_valid_indicator Pmark embed _ (hMarkValid _ (hHullM k ys))
 have hReach:∀k (ys:Fin k→X),Reach A0 (TupleSet (fun i=>(ys i).val)):=fun k ys=>⟨k,_,rfl,fun i=>(ys i).property⟩
 have hSub:∀k (ys:Fin k→X) x,Hull (TupleSet (fun i=>(ys i).val)) x→A0 x:=fun k ys=>reachable_hull_inside A0 _ hCvx (hReach k ys)
 have hEq:∀k (ys:Fin k→X),actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val))=G k ys:=by
   intro k ys
   rw[actualHullFunctional_eq P A0 _ (hReach k ys)]
   exact (hAgree _ (hHullM k ys) (hSub k ys)).2
 have hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>(ys i).val)))=S.vol (Hull (TupleSet (fun i=>(ys i).val))):=by
   intro k ys
   rw[(hAgree _ (hHullM k ys) (hSub k ys)).2]
   apply MS.equal _ (hHullM k ys) (finite_hull_convex _)
   intro x hx i
   have h:=hBox x (hSub k ys x hx) i
   have hd:=nat_nonnegative (K:=K) d
   unfold Bound at *;grind
 have hG:∀k ys,0≤G k ys∧G k ys≤1:=by
   intro k ys
   have hV:=hAgree _ (hHullM k ys) (hSub k ys)
   have h1:=vol_nonneg P _ hV.1
   have h2:=vol_mono P _ _ hV.1 hPA (hSub k ys)
   have hA1:vol P A0=1:=by
     change Pmark.E (fun x=>indicator A0 x.val)=1
     have he:(fun x:X=>indicator (K:=K) A0 x.val)=(fun _=>1):=by funext x;exact ind_eq_one _ _ x.property
     rw[he,Pmark.norm]
   rw[hV.2] at h1 h2
   rw[hA1] at h2
   exact ⟨h1,h2⟩
 let net:=flattenScaleNet M A0 t m Dflat test cover
 let extra:=List.ofFn net.D++(List.ofFn (fun i=>List.ofFn (net.test i))).flatten
 have hED:∀i,net.D i∈extra:=fun i=>List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
 have hET:∀i k,net.test i k∈extra:=fun i k=>List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩))
 have hD':∀i,M.valid (net.D i):=by
   intro i
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change M.valid (entries m Dflat test i).D
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j k) (test j k) at h
   rw[h];exact hD j k
 have hTest':∀i k,M.valid (net.test i k):=by
   intro i k
   obtain ⟨j,l,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change M.valid ((entries m Dflat test i).test k)
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j l) (test j l) at h
   rw[h];exact hTestValid j l k
 have hExtra:∀B,B∈extra→M.valid B:=by
   intro B hB
   rcases List.mem_append.mp hB with h|h
   · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact hD' i
   · obtain ⟨l,hl,hB⟩:=List.mem_flatten.mp h
     obtain ⟨i,hi⟩:=List.mem_ofFn.mp hl
     rw[←hi] at hB
     obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hB
     exact hTest' i k
 obtain ⟨N,Q,rep,eps,he,he1,he0,hQ,hNear,hSig⟩:=actual_body_signature_mesh sup A0 R hR hBox Pmark x0 hBall extra (fun B hB=>hMarkValid B (hExtra B hB))
 have hSD:∀n i j x,Dflat i j (embed (rep n (Q n x)))↔Dflat i j (embed x):=by
   intro n i j x
   obtain ⟨z,hz⟩:=flatten_contains m (fun i j=>PerLevelEntry.mk i.val (Dflat i j) (test i j)) i j
   have he:net.D z=Dflat i j:=by
     change (entries m Dflat test z).D=Dflat i j
     change entries m Dflat test z=PerLevelEntry.mk i.val (Dflat i j) (test i j) at hz
     rw[hz]
   rw[←he]
   exact hSig n (net.D z) (hED z) x
 have hST:∀n i j l x,test i j l (embed (rep n (Q n x)))↔test i j l (embed x):=by
   intro n i j l x
   obtain ⟨z,hz⟩:=flatten_contains m (fun i j=>PerLevelEntry.mk i.val (Dflat i j) (test i j)) i j
   have he:net.test z l=test i j l:=by
     change (entries m Dflat test z).test l=test i j l
     change entries m Dflat test z=PerLevelEntry.mk i.val (Dflat i j) (test i j) at hz
     rw[hz]
   rw[←he]
   exact hSig n (net.test z l) (hET z l) x
 have hPD:∀i j,P.valid (indicator (Dflat i j)):=fun i j=>pullback_valid_indicator Pmark embed _ (hMarkValid _ (hD i j))
 have hTestVol:∀i j k,cRate*power (2:K) i.val≤Pmark.E (indicator (fun x=>test i j k (embed x)))*lam:=by
   intro i j k
   rw[hMarkVol _ (hTestValid i j k) (hTestSub i j k)]
   exact hTest i j k
 have hGrowth:∀r k,Nsample≤2*r→tupleAverage Pmark (k+r) (growthSquare G r k)≤(k:K)*Dv+(k:K)*(k:K)*Bv:=by
   intro r k hr
   have hr':lam≤2*(r:K):=by rw[hLamN];exact cast_half Nsample r hr
   have hGEq:hullGrowthTerm P A0 embed r k=growthSquare G r k:=by
     funext xs
     unfold hullGrowthTerm growthSquare
     dsimp only
     change (actualHullFunctional P A0 (TupleSet (fun i=>(xs i).val))-actualHullFunctional P A0 (TupleSet (fun i=>(prefixTuple r k xs i).val)))*(actualHullFunctional P A0 (TupleSet (fun i=>(xs i).val))-actualHullFunctional P A0 (TupleSet (fun i=>(prefixTuple r k xs i).val)))=_
     rw[hEq,hEq]
   have hAdm':tupleAdmissible Pmark (k+r) (hullGrowthTerm P A0 embed r k):=by rw[hGEq];exact hAdmGrowth r k
   have hg:=actual_flat_continuous_fixed_growth sup M A0 hAv hCvx R C C' hR hC hBox F MF S Pmark embed (fun x=>x.property) hPA hHull hSlice
     t lam VN CB H M2 Mp cRate ht ht1 hLam hLT htA hTop hVN hVU hCB hH hM2 hMp hcRate hTopL hTopU
     m Dflat test cover i0 hPD hq (fun i j k=>hMarkValid _ (hTestValid i j k)) hTestVol hm hVol hMom2 hMomP hpN hpSumHalf hApHalf
     N Q rep hQ eps he he1 he0 hNear hSD hST r k hr' hAdm'
   rw[hGEq] at hg
   have hh:(k:K)*(k:K)*(budgetFirst q (cRate/2) CB H*t*t*VN)*(budgetFirst q (cRate/2) CB H*t*t*VN)=(k:K)*(k:K)*Bv:=by unfold Bv;simp only[Semiring.mul_assoc]
   change tupleAverage Pmark (k+r) (growthSquare G r k)≤(k:K)*Dv+(k:K)*(k:K)*(budgetFirst q (cRate/2) CB H*t*t*VN)*(budgetFirst q (cRate/2) CB H*t*t*VN) at hg
   rwa[hh] at hg
 have hPoAll:∀h,LipschitzOne h→
   ((n:K)*t*t*capLowerFactor sup d≤poissonTupleVar sup Pmark G Nsample∧poissonTupleVar sup Pmark G Nsample≤C2*C2*t*t*VN)∧
   Bound Rv (PoissonExpectation sup (Nsample:K) (fun j=>tupleAverage Pmark j (fun xs=>h ((posRoot sup 2 (poissonTupleVar sup Pmark G Nsample))⁻¹*(G j xs-poissonTupleMean sup Pmark G Nsample))))-normalMean sup Pgauss h):=by
   intro h hLip
   have Hraw:=actual_uniform_poisson_normal_test sup hd hn M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall t lam ht hLam hLT htA hTop
     m Dflat test cover i0 hD hTestValid hTestSub hq cRate VN CB H M2 Mp κ hcRate hVN hVU hCB hH hM2 hMp hκ hN ht1 hTopL hTopU hm hTest hVol hMom2 hMomP hpN hpSum hAp
     u a hu hCap D η hη hInner hDis hAdm1 hAdm2 Pgauss h (lip_squared_to_bound h hLip) hk htk hl httk (hhp h hLip) (hhm h hLip) (Qgauss h hLip) (hv h hLip) (hAdmH h hLip)
   dsimp only at Hraw
   constructor
   · unfold poissonTupleVar poissonTupleMean tupleMean
     rw[←hLamN,capLower_expand sup d n t]
     exact ⟨Hraw.1,Hraw.2.1⟩
   · unfold poissonTupleVar poissonTupleMean tupleMean Rv poissonRate
     rw[←hLamN,capAlpha_expand sup d κ]
     exact Hraw.2.2
 have hZeroLip:LipschitzOne (fun _:K=>0):=by
   intro a b
   have h:=sq_nonneg (a-b)
   unfold sq at h
   have h0:((0:K)-0)*(0-0)=0:=by grind
   rw[h0]
   exact h
 have Hvar:=(hPoAll (fun _=>0) hZeroLip).1
 obtain ⟨hα,hVarPos,hLower⟩:=root_lower_from_cap_count sup d n κ VN t hd hκ hVN ht hN
 have hVarL:α*α*t*t*VN≤poissonTupleVar sup Pmark G Nsample:=Std.le_trans hLower Hvar.1
 obtain ⟨hD0,hB0⟩:=positive_growth_parameters q (cRate/2) CB H M2 t VN ht hVN
 have Hfinal:=fixed_transfer_explicit_error sup Pmark Qseq G Law Nsample hG Dv Bv α t VN (C2*C2) Rv hD0 hB0 hα ht hVN hGrowth hVarL Hvar.2 hSmall (normalMean sup Pgauss) (fun h hh=>(hPoAll h hh).2)
 refine ⟨⟨Hfinal.1.1,?_⟩,Hfinal.2⟩
 have hh:4*(C2*C2)*t*t*VN=4*C2*C2*t*t*VN:=by simp only[Semiring.mul_assoc]
 rw[←hh]
 exact Hfinal.1.2
end R141ActualFixedCLT
#print axioms R141ActualFixedCLT.actual_fixed_hull_uniform_normal_test

