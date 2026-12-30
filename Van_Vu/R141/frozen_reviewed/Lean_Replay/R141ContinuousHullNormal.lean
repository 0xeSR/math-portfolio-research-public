
import R141SignatureHullNormal
import R141StandardizedHullLimit
namespace R141ContinuousHullNormal
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume R141ScaleLocalization R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141SignatureHullNormal R141StandardizedHullLimit R141RationalMoments R141PositiveRoots R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
set_option maxHeartbeats 2000000 in
theorem continuous_selected_cap_normal_test (sup:SupExists (K:=K)){A:Type}{d n m q J:Nat}(hd:0<d)(hn:0<n)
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
 (t lam:K)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)(htA:t<M.vol (Body normal off))(hTop:scaleHeight t J<M.vol (Body normal off))
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M (Body normal off) t)(i0:Fin d)
 (hD:∀i,M.valid (net.D i))(hTestValid:∀i k,M.valid (net.test i k))(hTestSub:∀i k x,net.test i k x→Body normal off x)
 (hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i k,rate i≤M.vol (net.test i k)*lam)
 (hTopRate:∀i,net.level i=J→topRate≤rate i)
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
 let s0:=posRoot sup 2 lower
 let P:=pullbackVolume Pmark (fun x=>x.val)
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let A1:=fun x=>capFirstBudget P net.D w wTop x.val
 let B1:=fun x y=>capSecondBudget P net.D w wTop x.val y.val
 let Ap:=Pmark.E (fun x=>pPow sup d (A1 x))
 let row:=Pmark.E (fun y=>Pmark.E (fun x=>A1 x*B1 x y)*Pmark.E (fun x=>A1 x*B1 x y))
 let Sraw:=posRoot sup 2 (18*lam*row)
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 let var:=sec-mu*mu
 let sig:=posRoot sup 2 var
 lower≤var∧var≤lam*Pmark.E (fun x=>A1 x*A1 x)∧
 Bound (lam*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap))
 (PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))))-normalMean sup Pgauss h):=by
 dsimp
 classical
 let A0:=Body normal off
 let X:Type:={x:V (K:=K) d // A0 x}
 let embed:=fun x:X=>x.val
 let P:=pullbackVolume Pmark embed
 let G:=actualHullFunctional P A0
 have hCvx:Convex A0:=body_convex normal off
 have hAgree:∀B,M.valid B→(∀z,B z→A0 z)→P.valid (indicator B)∧vol P B=M.vol B:=by
   intro B hV hSub
   exact ⟨pullback_valid_indicator Pmark embed B (hMarkValid B hV),by unfold P;rw[pullback_vol];exact hMarkVol B hV hSub⟩
 have hPA:P.valid (indicator A0):=(hAgree _ hAv (fun _ h=>h)).1
 have hOne:P.I (fun _=>1)=1:=Pmark.norm
 have hHull:∀Q,Reach A0 Q→P.valid (indicator (Hull Q)):=by
   intro Q hQ
   obtain ⟨k,xs,hEq,hA⟩:=hQ
   let ys:Fin k→X:=fun i=>⟨xs i,hA i⟩
   have hEq':Q=TupleSet (fun i=>(ys i).val):=hEq
   rw[hEq']
   exact pullback_valid_indicator Pmark embed _ (hMarkValid _ (hHullM k ys))
 have hReach:∀k (ys:Fin k→X),Reach A0 (TupleSet (fun i=>(ys i).val)):=fun k ys=>⟨k,_,rfl,fun i=>(ys i).property⟩
 have hSub:∀k (ys:Fin k→X) x,Hull (TupleSet (fun i=>(ys i).val)) x→A0 x:=fun k ys=>reachable_hull_inside A0 _ hCvx (hReach k ys)
 have hEq:∀k (ys:Fin k→X),G (TupleSet (fun i=>(ys i).val))=M.vol (Hull (TupleSet (fun i=>(ys i).val))):=by
   intro k ys;unfold G;rw[actualHullFunctional_eq P A0 _ (hReach k ys)]
   exact (hAgree _ (hHullM k ys) (hSub k ys)).2
 have hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>(ys i).val)))=S.vol (Hull (TupleSet (fun i=>(ys i).val))):=by
   intro k ys
   rw[(hAgree _ (hHullM k ys) (hSub k ys)).2]
   apply MS.equal _ (hHullM k ys) (finite_hull_convex _)
   intro x hx i
   have h:=hBox x (hSub k ys x hx) i
   have hd:=nat_nonnegative (K:=K) d
   unfold Bound at *;grind
 have hE1:∀k,(fun ys:Fin k→X=>G (TupleSet (fun i=>(ys i).val)))=(fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))):=fun k=>funext (hEq k)
 have hE2:∀k,(fun ys:Fin k→X=>G (TupleSet (fun i=>(ys i).val))*G (TupleSet (fun i=>(ys i).val)))=(fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))*M.vol (Hull (TupleSet (fun i=>(ys i).val)))):=by intro k;funext ys;rw[hEq]
 have hAdm1':∀k,tupleAdmissible Pmark k (fun ys=>G (TupleSet (fun i=>(ys i).val))):=by intro k;rw[hE1 k];exact hAdm1 k
 have hAdm2':∀k,tupleAdmissible Pmark k (fun ys=>let z:=G (TupleSet (fun i=>(ys i).val));z*z):=by intro k;change tupleAdmissible Pmark k (fun ys=>G (TupleSet (fun i=>(ys i).val))*G (TupleSet (fun i=>(ys i).val)));rw[hE2 k];exact hAdm2 k
 have hAdmH':∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>(ys i).val))-mu))):=by
   intro mu sig hs k
   have e:(fun ys:Fin k→X=>h (sig⁻¹*(G (TupleSet (fun i=>(ys i).val))-mu)))=(fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu))):=by funext ys;rw[hEq]
   rw[e];exact hAdmH mu sig hs k
 let extra:=List.ofFn net.D++(List.ofFn (fun i=>List.ofFn (net.test i))).flatten
 have hED:∀i,net.D i∈extra:=fun i=>List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
 have hET:∀i k,net.test i k∈extra:=fun i k=>List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩))
 have hExtra:∀B,B∈extra→M.valid B:=by
   intro B hB
   rcases List.mem_append.mp hB with h|h
   · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact hD i
   · obtain ⟨l,hl,hB⟩:=List.mem_flatten.mp h
     obtain ⟨i,hi⟩:=List.mem_ofFn.mp hl
     rw[←hi] at hB
     obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hB
     exact hTestValid i k
 let eps:=fun j:Nat=>((j+1:Nat):K)⁻¹
 let δ:=fun j=>eps j/2
 have hEps:∀j,0<eps j:=fun j=>Field.IsOrdered.inv_pos_iff.mpr (cast_succ_positive j)
 have hEps1:∀j,eps j≤1:=by
   intro j
   have hn:1≤((j+1:Nat):K):=by have h:=nat_nonnegative (K:=K) j;grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hn (Std.le_of_lt (hEps j))
   have hh:((j+1:Nat):K)*eps j=1:=Field.mul_inv_cancel (cast_succ_nonzero j)
   rw[hh] at h;grind
 have hδ:∀j,0<δ j:=by intro j;have h:=hEps j;unfold δ;grind
 have hNets:∀j,∃m:Nat,∃c:Fin m→X,∀x:X,∃i,CoordNear (δ j) x.val (c i).val:=fun j=>finite_coord_net sup A0 R (δ j) hR (hδ j) hBox
 let m0:=fun j=>Classical.choose (hNets j)
 let centers:=fun j=>Classical.choose (Classical.choose_spec (hNets j))
 have hNet:∀j (x:X),∃i,CoordNear (δ j) x.val (centers j i).val:=fun j=>Classical.choose_spec (Classical.choose_spec (hNets j))
 let q0:=fun j=>firstQuantizer A0 (δ j) (centers j) (hNet j)
 have hQ0:∀j i,Pmark.valid (fiberInd (q0 j) i):=fun j=>first_quantizer_valid A0 (δ j) (centers j) (hNet j) Pmark (fun i=>hBall (δ j) (centers j i))
 have hNear0:∀j (x:X),CoordNear (δ j) x.val (centers j (q0 j x)).val:=fun j x=>(first_quantizer_spec A0 (δ j) (centers j) (hNet j) x).1
 let hQuant:=fun j=>R141LocalVolumeVariance.quantized_selected_cap_variance_lower sup hd M L P normal off hAv hAgree R hR hBox hHull Pmark embed (fun x=>x.property)
    hMarkValid hMarkVol x0 (q0 j) (centers j) (δ j) (hNear0 j) (hQ0 j) u a hu t lam ht hLam hLT hCap D η hη hInner hDis extra hExtra
 let N:=fun j=>Classical.choose (hQuant j)
 let Q:=fun j=>Classical.choose (Classical.choose_spec (hQuant j))
 let rep:=fun j=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 have hSpec:=fun j=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 have hQ:∀j i,Pmark.valid (fiberInd (Q j) i):=fun j=>(hSpec j).1
 have hNear:∀j x,CoordNear (eps j) (embed x) (embed (rep j (Q j x))) :=by
   intro j x;have h:CoordNear (δ j+δ j) (embed x) (embed (rep j (Q j x))):=(hSpec j).2.1 x
   have he:δ j+δ j=eps j:=by unfold δ;grind
   rw[he] at h;exact h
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
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let A1:=fun x:X=>capFirstBudget P net.D w wTop x.val
 let B1:=fun x y:X=>capSecondBudget P net.D w wTop x.val y.val
 let Ap:=Pmark.E (fun x=>pPow sup d (A1 x))
 let row:=Pmark.E (fun y=>Pmark.E (fun x=>A1 x*B1 x y)*Pmark.E (fun x=>A1 x*B1 x y))
 let Sraw:=posRoot sup 2 (18*lam*row)
 let budget:=lam*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap)
 let Vmax:=lam*Pmark.E (fun x=>A1 x*A1 x)
 have hDP:∀i,P.valid (indicator (net.D i)):=fun i=>pullback_valid_indicator Pmark embed _ (hMarkValid _ (hD i))
 have hTest':∀i k,rate i≤Pmark.E (indicator (fun x:X=>net.test i k x.val))*lam:=by
   intro i k;rw[hMarkVol _ (hTestValid i k) (hTestSub i k)];exact hTest i k
 have hFin:∀j,let p:=pushWeight Pmark (Q j)
   let ins:=fun z i=>stateInsert z (embed (rep j i))
   let mu:=markedSingle sup p ins (fun _=>False) lam G
   let var:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-mu*mu
   let sig:=posRoot sup 2 var
   (s0*s0≤var∧var≤Vmax)∧Bound budget (markedSingle sup p ins (fun _=>False) lam (fun z=>h (sig⁻¹*(G z-mu)))-normalMean sup Pgauss h):=by
   intro j
   have hVar:= (hSpec j).2.2.2
   have hV':s0*s0≤markedSingle sup (pushWeight Pmark (Q j)) (fun z i=>stateInsert z (embed (rep j i))) (fun _=>False) lam (fun z=>G z*G z)-
       markedSingle sup (pushWeight Pmark (Q j)) (fun z i=>stateInsert z (embed (rep j i))) (fun _=>False) lam G*markedSingle sup (pushWeight Pmark (Q j)) (fun z i=>stateInsert z (embed (rep j i))) (fun _=>False) lam G:=by rw[hS0];exact hVar
   have hSD:∀i x,net.D i (embed (rep j (Q j x)))↔net.D i (embed x):=fun i x=>(hSpec j).2.2.1 _ (hED i) x
   have hST:∀i k x,net.test i k (embed (rep j (Q j x)))↔net.test i k (embed x):=fun i k x=>(hSpec j).2.2.1 _ (hET i k) x
   have hN:=actual_signature_hull_normal_bound sup M A0 hAv hCvx R C hR hC hBox F MF t ht htA hTop net i0 P hPA hOne hDP hHull Pmark embed (fun x=>x.property) (Q j) (rep j) (hQ j) hSD hST lam hLam hq rate topRate ha hRate hTest' hTopRate Pgauss h hLip hk htk hl httk hhp hhm Qgauss hv s0 hs0 hV'
   exact ⟨⟨hV',hN.1⟩,hN.2⟩
 have hLim:=standardized_hull_test_limit sup P A0 hPA hCvx hHull Pmark embed (fun x=>x.property) R C' hC' hBox S hSlice N Q rep hQ eps (fun j=>Std.le_of_lt (hEps j)) hEps1 (reciprocal_null sup) hNear lam hLam s0 Vmax hs0 hAdm1' hAdm2' (fun j=>(hFin j).1) h hLip hAdmH' budget (normalMean sup Pgauss h) (fun j=>(hFin j).2)
 dsimp at hLim
 have e1:(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>(ys i).val))))=(fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val))))):=by funext k;rw[hE1 k]
 have e2:(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>(ys i).val))*G (TupleSet (fun i=>(ys i).val))))=(fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))*M.vol (Hull (TupleSet (fun i=>(ys i).val))))):=by funext k;rw[hE2 k]
 rw[hS0,e1,e2] at hLim
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))*M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sig:=posRoot sup 2 (sec-mu*mu)
 have e3:(fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>(ys i).val))-mu))))=(fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(M.vol (Hull (TupleSet (fun i=>(ys i).val)))-mu)))):=by
   funext k;congr 1;funext ys;rw[hEq]
 refine ⟨hLim.1,hLim.2.1,?_⟩
 have hT:=hLim.2.2
 change Bound budget (PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>(ys i).val))-mu))))-normalMean sup Pgauss h) at hT
 rw[e3] at hT
 exact hT
end R141ContinuousHullNormal
#print axioms R141ContinuousHullNormal.continuous_selected_cap_normal_test

