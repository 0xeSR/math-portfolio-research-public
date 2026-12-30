
import R141SignatureHullNormal
import R141StandardizedHullLimit
import R141ContinuousHullNormal
import R141ActualFlatIntegrals
import R141UniformRateAlgebra
namespace R141IntegratedPoissonCLT
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume R141ScaleLocalization R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141SignatureHullNormal R141StandardizedHullLimit R141RationalMoments R141PositiveRoots R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein SmartMatrixLimit SmartCompactSequence R141ActualFlatIntegrals R141FlattenScaleNet R141NormalizedMultiScaleIntegrals R141UniformRateAlgebra R141ContinuousHullNormal
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem positive_budget_constants (sup:SupExists (K:=K))(d q:Nat)(c CB H M2 Mp:K)(hc:0<c)(hCB:0≤CB)(hH:0<H)(hM2:0≤M2)(hMp:0≤Mp):
 let T:=CB*(1+(q:K)*power (5/(c/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(c/4)) 4
 let C1:=Ttop+2*T*(CB*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(CB+Mp)*pRoot sup d H*C2
 0≤Cr∧0≤Cp:=by
 dsimp
 let T:=CB*(1+(q:K)*power (5/(c/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(c/4)) 4
 have hq:0≤(q:K):=nat_nonnegative q
 have hc4:0<c/4:=by grind
 have hT:0≤T:=by
   have h:=R141PoissonAnalytic.power_positive (5/(c/4)) (by have hh:=OrderedRing.mul_pos (show (0:K)<5 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc4);grind) 5
   have hh:=OrderedRing.mul_nonneg hq (Std.le_of_lt h)
   unfold T;exact OrderedRing.mul_nonneg hCB (by grind)
 have hTtop:0≤Ttop:=by
   have h:=R141PoissonAnalytic.power_positive (16/(c/4)) (by have hh:=OrderedRing.mul_pos (show (0:K)<16 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc4);grind) 4
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hq) (Std.le_of_lt h)
 have hH0:=Std.le_of_lt hH
 have hC1:0≤Ttop+2*T*(CB*H):=by
   have h:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) hT) (OrderedRing.mul_nonneg hCB hH0)
   grind
 have hC2:0≤Ttop+2*T*(1+M2*H):=by
   have h:=OrderedRing.mul_nonneg hM2 hH0
   have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) hT) (show 0≤1+M2*H by grind)
   grind
 have hR:=Std.le_of_lt (pRoot_positive sup d H hH)
 have hp2:=pPow_nonneg sup d 2 (by grind)
 have hpT:=pPow_nonneg sup d T hT
 have hpTop:=pPow_nonneg sup d Ttop hTtop
 change 0≤Ttop*(Ttop+2*T*(CB*H))+2*T*(CB+Mp)*pRoot sup d H*(Ttop+2*T*(1+M2*H))∧_
 constructor
 · have h1:=OrderedRing.mul_nonneg hTtop hC1
   have h2:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) hT) (show 0≤CB+Mp by grind)) hR) hC2
   grind
 · change 0≤pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
   have h1:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) hp2) hpT) (OrderedRing.mul_nonneg hMp hH0)
   exact OrderedRing.mul_nonneg hp2 (by grind)
theorem actual_flat_row_nonnegative (sup:SupExists (K:=K)){X:Type}{d J q:Nat}
 (P:Volume X K)(m:Fin (J+1)→Nat)(D:(i:Fin (J+1))→Fin (m i)→X→Prop)
 (test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop)(c:K)
 (hD:∀i j,P.valid (indicator (D i j)))
 (hAp:P.valid (fun x=>pPow sup d (flatFirst sup P c m D test x))):
 let a:=flatFirst sup P c m D test
 let b:=flatSecond sup P c m D test
 0≤P.I (fun x=>pPow sup d (a x))∧0≤P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y)):=by
 dsimp
 classical
 let E:=entries m D test
 let w:=flatWeights sup c m D test
 let eps:=flatTop sup q c m
 have hq:0≤(q:K):=nat_nonnegative q
 have hw:∀i,0≤w i:=by intro i;unfold w flatWeights;split;grind;exact OrderedRing.mul_nonneg hq (Std.le_of_lt (exp_positive sup _))
 have heps:0≤eps:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (nat_nonnegative _) hq) (Std.le_of_lt (exp_positive sup _))
 have hDflat:∀i,P.valid (indicator (E i).D):=by
   intro i
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   have he:E i=PerLevelEntry.mk j.val (D j k) (test j k):=h
   rw[he];exact hD j k
 obtain ⟨ha,hb⟩:=cap_budgets_nonnegative P (fun i=>(E i).D) hDflat w eps hw heps
 obtain ⟨hAv,hBv,hRow⟩:=cap_budget_row_valid P (fun i=>(E i).D) hDflat w eps
 let a:=flatFirst sup P c m D test
 let b:=flatSecond sup P c m D test
 have h0:P.I (fun _=>0)=0:=by
   have h:=P.linear_scale 0 (fun _=>1) (P.const 1)
   have he:(fun _:X=>(0:K)*1)=(fun _=>0):=by funext x;grind
   rw[he] at h
   grind
 constructor
 · have h:=P.monotone _ _ (P.const 0) hAp (fun x=>pPow_nonneg sup d (a x) (ha x))
   rwa[h0] at h
 · have h:=P.monotone _ _ (P.const 0) (P.mul _ _ hRow hRow) (fun y=>sq_nonneg (P.I (fun x=>a x*b x y)))
   rwa[h0] at h
theorem variance_root_lower (sup:SupExists (K:=K))(d n:Nat)(t κ VN:K)(hd:0<d)(hn:0<n)(ht:0<t)(hκ:0<κ)(hN:κ*VN≤(n:K)):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let lower:=(n:K)*t*t*(v*qProb)*(v*qProb)*c
 let s0:=posRoot sup 2 lower
 let α:=posRoot sup 2 (κ*(v*qProb)*(v*qProb)*c)
 0<s0∧0<α∧(α*t)*(α*t)*VN≤s0*s0:=by
 dsimp
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let f:K:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let lower:=(n:K)*t*t*(v*qProb)*(v*qProb)*c
 let s0:=posRoot sup 2 lower
 have hk0:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hr0:0<r:=by unfold r;have h:=OrderedRing.mul_pos hk0 (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<32 by grind));grind
 have hd0:0<(d:K):=by cases d with |zero=>omega |succ d=>exact cast_succ_positive _
 have he0':0<e:=by unfold e;have h:=OrderedRing.mul_pos hr0 (Field.IsOrdered.inv_pos_iff.mpr (show 0<4*((d:K)+1) by grind));grind
 have hf0:0<f:=by
   unfold f
   exact Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) (OrderedRing.mul_pos
      (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hk0)) _)
      (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) (coeff_positive d)) _)))
 have hc0:0<c:=OrderedRing.mul_pos hf0 (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) he0') _)
 have hv0:0<v:=OrderedRing.mul_pos hf0 (R141PoissonAnalytic.power_positive _ (by grind) _)
 have hZ:=partition_ge_one sup 1 (by grind)
 have hcf:0<c/(1+c):=by have h:=OrderedRing.mul_pos hc0 (Field.IsOrdered.inv_pos_iff.mpr (show 0<1+c by grind));grind
 have hQP:0<qProb:=OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (R141PoissonAnalytic.power_positive _ hcf _)
 have hn0:0<(n:K):=by cases n with |zero=>omega |succ n=>exact cast_succ_positive _
 have hLow:0<lower:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hn0 ht) ht) (OrderedRing.mul_pos hv0 hQP)) (OrderedRing.mul_pos hv0 hQP)) hc0
 have hs0:0<s0:=(positive_root_square_eq sup lower hLow).1
 have hS0:s0*s0=lower:=(positive_root_square_eq sup lower hLow).2

 let α:=posRoot sup 2 (κ*(v*qProb)*(v*qProb)*c)
 have hα0:0<κ*(v*qProb)*(v*qProb)*c:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hκ (OrderedRing.mul_pos hv0 hQP)) (OrderedRing.mul_pos hv0 hQP)) hc0
 obtain ⟨hα,hαsq⟩:=positive_root_square_eq sup _ hα0
 change 0<α at hα
 change α*α=κ*(v*qProb)*(v*qProb)*c at hαsq
 have hSig:(α*t)*(α*t)*VN≤s0*s0:=by
   rw[hS0]
   have he:(α*t)*(α*t)*VN=(α*α)*t*t*VN:=by grind
   rw[he,hαsq]
   have hx:=OrderedRing.mul_le_mul_of_nonneg_right hN (Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) (OrderedRing.mul_pos hv0 hQP)) (OrderedRing.mul_pos hv0 hQP)) hc0))
   unfold lower
   calc
     _=(κ*VN)*(t*t*(v*qProb)*(v*qProb)*c):=by grind
     _≤_:=hx
     _=_:=by grind
 exact ⟨hs0,hα,hSig⟩
theorem rate_bound_mono (a b x:K)(hab:a≤b)(hx:Bound a x):Bound b x:=by unfold Bound at *;grind
theorem rate_variance_transfer (lam t C V var A:K)(hLam:0≤lam)(hLT:lam*t=1)(hVar:var≤lam*A)(hA:A≤C*C*t*t*t*V):var≤C*C*t*t*V:=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hA hLam
 have he:lam*(C*C*t*t*t*V)=(lam*t)*(C*C*t*t*V):=by grind
 rw[he,hLT] at h
 grind
set_option maxHeartbeats 2000000 in
theorem actual_uniform_poisson_normal_test (sup:SupExists (K:=K)){A:Type}{d n q J:Nat}(hd:0<d)(hn:0<n)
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
 (t lam:K)(ht:0<t)(hLam:1≤lam)(hLT:lam*t=1)(htA:t<M.vol (Body normal off))(hTop:scaleHeight t J<M.vol (Body normal off))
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
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(hu:∀i,∃j,u i j≠0)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (η:Fin n→K)(hη:∀i,0<η i)(hInner:∀i,ContainsBox (η i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x))
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 (Pgauss:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:Pgauss.valid (fun t=>h t*rho sup t))(hhm:Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Qgauss:TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (hAdmH:∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu)))):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let lower:=(n:K)*t*t*(v*qProb)*(v*qProb)*c
 let α:=posRoot sup 2 (κ*(v*qProb)*(v*qProb)*c)
 let T:=CB*(1+(q:K)*power (5/(cRate/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(cRate/4)) 4
 let C1:=Ttop+2*T*(CB*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(CB+Mp)*pRoot sup d H*C2
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 let var:=sec-mu*mu
 let sig:=posRoot sup 2 var
 lower≤var∧var≤C2*C2*t*t*VN∧
 Bound (10*(5*Cr*α⁻¹*α⁻¹+Cp*pPow sup d α⁻¹)*(posRoot sup (2*(2*denom d+1)) VN)⁻¹)
 (PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))-normalMean sup Pgauss h):=by
 dsimp
 classical
 let P:=pullbackVolume Pmark (fun x=>x.val)
 let net:=flattenScaleNet M (Body normal off) t m Dflat test cover
 let rate:=fun i:Fin (totalSize m)=>cRate*power (2:K) (net.level i)
 let topRate:=cRate*power (2:K) J
 have hNetD:∀i,M.valid (net.D i):=by
   intro i
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change M.valid ((entries m Dflat test i).D)
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j k) (test j k) at h
   rw[h];exact hD j k
 have hNetTest:∀i k,M.valid (net.test i k):=by
   intro i k
   obtain ⟨j,l,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change M.valid ((entries m Dflat test i).test k)
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j l) (test j l) at h
   rw[h];exact hTestValid j l k
 have hNetSub:∀i k x,net.test i k x→Body normal off x:=by
   intro i k x
   obtain ⟨j,l,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change (entries m Dflat test i).test k x→_
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j l) (test j l) at h
   rw[h];exact hTestSub j l k x
 have hRate:∀i,0≤rate i:=fun i=>Std.le_of_lt (OrderedRing.mul_pos hcRate (R141PoissonAnalytic.power_positive _ (show 0<(2:K) by grind) _))
 have hTopRate:0≤topRate:=Std.le_of_lt (OrderedRing.mul_pos hcRate (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hNetMass:∀i k,rate i≤M.vol (net.test i k)*lam:=by
   intro i k
   obtain ⟨j,l,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (Dflat j k) (test j k)) i
   change cRate*power (2:K) (entries m Dflat test i).level≤M.vol ((entries m Dflat test i).test k)*lam
   change entries m Dflat test i=PerLevelEntry.mk j.val (Dflat j l) (test j l) at h
   rw[h];exact hTest j l k
 have hRateTop:∀i,net.level i=J→topRate≤rate i:=by
   intro i hi;unfold rate topRate;rw[hi];exact Std.le_refl _
 have hLam0:0≤lam:=Std.le_trans (show 0≤(1:K) by grind) hLam
 have hNormal:=continuous_selected_cap_normal_test sup hd hn M L normal off hAv R C C' hR hC hC' hBox F MF S MS hHullM Pmark hMarkValid hMarkVol x0 hBall t lam ht hLam0 hLT htA hTop net i0 hNetD hNetTest hNetSub hq rate topRate hRate hTopRate hNetMass hRateTop u a hu hCap D η hη hInner hDis hAdm1 hAdm2 Pgauss h hLip hk htk hl httk hhp hhm Qgauss hv hAdmH
 have hPD:∀i j,P.valid (indicator (Dflat i j)):=fun i j=>pullback_valid_indicator Pmark _ _ (hMarkValid _ (hD i j))
 have hBud:=actual_flat_integrated_budgets sup P Pmark.norm m Dflat test hPD t lam VN CB H M2 Mp cRate ht ht1 hLam hLT hVN hVU hCB hH hM2 hMp hcRate hTopL hTopU hm hVol hMom2 hMomP hpN hpSum hAp
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let f:K:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let lower:=(n:K)*t*t*(v*qProb)*(v*qProb)*c
 let s0:=posRoot sup 2 lower
 let α:=posRoot sup 2 (κ*(v*qProb)*(v*qProb)*c)
 let T:=CB*(1+(q:K)*power (5/(cRate/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(cRate/4)) 4
 let C1:=Ttop+2*T*(CB*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(CB+Mp)*pRoot sup d H*C2
 let A1:=flatFirst sup P cRate m Dflat test
 let B1:=flatSecond sup P cRate m Dflat test
 let Ap:=P.I (fun x=>pPow sup d (A1 x))
 let row:=P.I (fun y=>P.I (fun x=>A1 x*B1 x y)*P.I (fun x=>A1 x*B1 x y))
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 let var:=sec-mu*mu
 let sig:=posRoot sup 2 var
 obtain ⟨hs0,hα,hSig⟩:=variance_root_lower sup d n t κ VN hd hn ht hκ hN
 have hNormal':lower≤var∧var≤lam*P.I (fun x=>A1 x*A1 x)∧
   Bound (lam*10*(s0⁻¹*s0⁻¹*posRoot sup 2 (18*lam*row)+pPow sup d s0⁻¹*Ap))
    (PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))-normalMean sup Pgauss h):=hNormal
 have hBud':P.I A1≤C1*t*t*VN∧P.I (fun x=>A1 x*A1 x)≤C2*C2*t*t*t*VN∧Ap≤Cp*t*pPow sup d t*VN∧row≤Cr*Cr*t*t*t*t*t*t*t*VN*(pRoot sup d VN*pRoot sup d VN):=hBud
 obtain ⟨hCr,hCp⟩:=positive_budget_constants sup d q cRate CB H M2 Mp hcRate hCB hH hM2 hMp
 obtain ⟨hAp0,hRow0⟩:=actual_flat_row_nonnegative sup P m Dflat test cRate hPD hAp
 have hRateB:=poisson_uniform_rate_from_integrals sup d t lam VN α Cr Cp s0 Ap row ht hLam0 hLT hVN hα hCr hCp hs0 hAp0 hRow0 hSig hBud'.2.2.2 hBud'.2.2.1
 have hVarB:=rate_variance_transfer lam t C2 VN var (P.I (fun x=>A1 x*A1 x)) hLam0 hLT hNormal'.2.1 hBud'.2.1
 refine ⟨hNormal'.1,hVarB,?_⟩
 exact rate_bound_mono _ _ _ hRateB hNormal'.2.2
end R141IntegratedPoissonCLT
#print axioms R141IntegratedPoissonCLT.actual_uniform_poisson_normal_test

