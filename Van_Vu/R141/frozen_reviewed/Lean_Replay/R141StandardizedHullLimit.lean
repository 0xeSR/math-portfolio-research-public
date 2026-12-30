import R141HullVarianceLimit
namespace R141StandardizedHullLimit
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141CapNet SmartMatrixLimit SmartCompactSequence R141HullVarianceLimit
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem quantized_hull_moments_limit (sup:SupExists (K:=K)){X:Type}{d:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hCvx:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (R C:K)(hC:0≤C)(hA:Box R A)(S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (m:Nat→Nat)(q:(n:Nat)→X→Fin (m n))(rep:(n:Nat)→Fin (m n)→X)(hQ:∀n i,Pmark.valid (fiberInd (q n) i))
 (e:Nat→K)(he:∀n,0≤e n)(he1:∀n,e n≤1)(he0:Conv e 0)
 (hNear:∀n x,CoordNear (e n) (embed x) (embed (rep n (q n x))))
 (lam:K)(hLam:0≤lam)
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>actualHullFunctional P A (TupleSet (fun i=>embed (ys i)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=actualHullFunctional P A (TupleSet (fun i=>embed (ys i)));z*z))
 :
 let G:=actualHullFunctional P A
 let a:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))))
 let b:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=G (TupleSet (fun i=>embed (ys i)));z*z))
 (Conv (fun n=>markedSingle sup (pushWeight Pmark (q n)) (fun z i=>stateInsert z (embed (rep n i))) (fun _=>False) lam G) a)∧
 (Conv (fun n=>let p:=pushWeight Pmark (q n);let ins:=fun z i=>stateInsert z (embed (rep n i));markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G) (b-a*a)):=by
 dsimp
 let G:=actualHullFunctional P A
 let ins:=fun z x=>stateInsert z (embed x)
 obtain ⟨M,hM,hG⟩:=hull_functional_bounded P A hAv hCvx hHull
 have hG2:∀z,bounded (M*M) (G z*G z):=fun z=>bounded_mul M M _ _ (hG z) (hG z)
 have hA1:∀k,tupleAdmissible Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)):=by
   intro k
   have eq:(fun ys:Fin k→X=>G (runTuple ins k (fun _=>False) ys))=(fun ys=>G (TupleSet (fun i=>embed (ys i)))):=by
     funext ys;rw[run_embedded_tuple]
   rw[eq];exact hAdm1 k
 have hA2:∀k,tupleAdmissible Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys)):=by
   intro k
   have eq:(fun ys:Fin k→X=>G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys))=(fun ys=>G (TupleSet (fun i=>embed (ys i)))*G (TupleSet (fun i=>embed (ys i)))):=by
     funext ys;rw[run_embedded_tuple]
   rw[eq];exact hAdm2 k
 let err:=fun n=>2*e n*C*(d:K)
 have hErr0:∀n,0≤err n:=fun n=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (he n)) hC) (nat_nonnegative d)
 have hErr:Conv err 0:=by
   have h:=conv_mul (fun _=>2*C*(d:K)) e _ _ (conv_const _) he0
   have heq:(fun n=>2*C*(d:K)*e n)=err:=by funext n;unfold err;grind
   have heq0:2*C*(d:K)*0=0:=by grind
   rw[heq,heq0] at h
   exact h
 have hErr2:Conv (fun n=>err n*(2*M)) 0:=by
   have h:=conv_mul err (fun _=>2*M) 0 _ hErr (conv_const _)
   rw[show (0:K)*(2*M)=0 by grind] at h
   exact h
 have hPt:∀k n (ys:Fin k→X),Bound (err n) (G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))-G (runTuple ins k (fun _=>False) ys)):=by
   intro k n ys
   exact actual_hull_tuple_near sup P A embed hEmbed R C hA S hSlice _ ys (e n) (he n) (he1 n) (fun i=>near_symm _ _ _ (hNear n (ys i)))
 have hPt2:∀k n (ys:Fin k→X),Bound (err n*(2*M)) (G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))*G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))-G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys)):=by
   intro k n ys
   let a:=G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))
   let b:=G (runTuple ins k (fun _=>False) ys)
   have hAB:Bound (err n) (a-b):=hPt k n ys
   have ha:Bound M a:=hG _
   have hb:Bound M b:=hG _
   have hab:Bound (2*M) (a+b):=by unfold Bound at *;grind
   have h:=bound_product _ _ _ _ (hErr0 n) (show 0≤2*M by grind) hAB hab
   have he:(a-b)*(a+b)=a*a-b*b:=by grind
   rw[he] at h
   exact h
 have hUni1:∀k eps,0<eps→∃N:Nat,∀n,N≤n→∀ys:Fin k→X,Bound eps (G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))-G (runTuple ins k (fun _=>False) ys)):=by
   intro k eps heps
   obtain ⟨N,hN⟩:=hErr eps heps
   refine ⟨N,fun n hn ys=>?_⟩
   have h:=hN n hn
   exact bound_relax _ _ _ (hPt k n ys) (by unfold Bound at h;grind)
 have hUni2:∀k eps,0<eps→∃N:Nat,∀n,N≤n→∀ys:Fin k→X,Bound eps (G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))*G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))-G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys)):=by
   intro k eps heps
   obtain ⟨N,hN⟩:=hErr2 eps heps
   refine ⟨N,fun n hn ys=>?_⟩
   have h:=hN n hn
   exact bound_relax _ _ _ (hPt2 k n ys) (by unfold Bound at h;grind)
 have hc1:=quantized_poisson_convergence sup Pmark ins (fun _=>False) m q rep hQ lam M hLam hM G (fun _=>G) hG (fun _=>hG) hA1 hUni1
 have hc2:=quantized_poisson_convergence sup Pmark ins (fun _=>False) m q rep hQ lam (M*M) hLam (sq_nonneg M) (fun z=>G z*G z) (fun _ z=>G z*G z) hG2 (fun _=>hG2) hA2 hUni2
 have hConv:=conv_sub _ _ _ _ hc2 (conv_mul _ _ _ _ hc1 hc1)
 have e1:(fun k=>tupleAverage Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)))=(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i))))):=by
   funext k;congr 1;funext ys;rw[run_embedded_tuple]
 have e2:(fun k=>tupleAverage Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys)))=(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))*G (TupleSet (fun i=>embed (ys i))))):=by
   funext k;congr 1;funext ys;rw[run_embedded_tuple]
 rw[e1] at hc1
 rw[e1,e2] at hConv
 exact ⟨hc1,hConv⟩
end R141StandardizedHullLimit
#print axioms R141StandardizedHullLimit.quantized_hull_moments_limit

namespace R141StandardizedHullLimit
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization SmartMatrixLimit SmartCompactSequence R141PositiveRoots R141RationalMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem positive_root_square_eq (sup:SupExists (K:=K))(x:K)(hx:0<x):
 0<posRoot sup 2 x∧posRoot sup 2 x*posRoot sup 2 x=x:=by
 have h:=root_spec sup 2 (by omega) x hx
 refine ⟨h.1,?_⟩
 have he:=h.2
 simp only[power] at he
 grind
theorem root_two_conv_lower (sup:SupExists (K:=K))(f:Nat→K)(x s:K)(hs:0<s)
 (hf:Conv f x)(hF:∀n,s*s≤f n):
 Conv (fun n=>posRoot sup 2 (f n)) (posRoot sup 2 x)∧
 s≤posRoot sup 2 x∧∀n,s≤posRoot sup 2 (f n):=by
 have hX:=conv_le (fun _=>s*s) f (s*s) x (conv_const _) hf hF
 have hs2:0<s*s:=OrderedRing.mul_pos hs hs
 have hx:0<x:=by grind
 have hR:=positive_root_square_eq sup x hx
 have hFn:∀n,0<posRoot sup 2 (f n)∧posRoot sup 2 (f n)*posRoot sup 2 (f n)=f n:=fun n=>positive_root_square_eq sup _ (by have h:=hF n;grind)
 have hS:s≤posRoot sup 2 x:=nonneg_root_le _ _ (by grind) (by have h:=hR.1;grind) (by rw[hR.2];exact hX)
 have hSn:∀n,s≤posRoot sup 2 (f n):=fun n=>nonneg_root_le _ _ (by grind) (by have h:=(hFn n).1;grind) (by rw[(hFn n).2];exact hF n)
 refine ⟨?_,hS,hSn⟩
 intro eps heps
 have hE:0<eps*s:=OrderedRing.mul_pos heps hs
 obtain ⟨N,hN⟩:=hf (eps*s) hE
 refine ⟨N,?_⟩
 intro n hn
 let a:=posRoot sup 2 (f n)
 let b:=posRoot sup 2 x
 have hA:s≤a:=hSn n
 have hB:s≤b:=hS
 have hD:0<a+b:=by grind
 have hE':Bound (eps*s) (a*a-b*b):=by unfold a b;rw[(hFn n).2,hR.2];exact hN n hn
 have hMul:eps*s≤eps*(a+b):=OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)
 have hEq:(a-b)*(a+b)=a*a-b*b:=by grind
 rw[←hEq] at hE'
 constructor
 · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hD).1
   have h1:=hE'.1
   grind
 · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hD).1
   have h1:=hE'.2
   grind
end R141StandardizedHullLimit
#print axioms R141StandardizedHullLimit.root_two_conv_lower

namespace R141StandardizedHullLimit
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization SmartMatrixLimit SmartCompactSequence R141PositiveRoots R141RationalMoments R141HullVarianceLimit
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem standardized_hull_test_limit (sup:SupExists (K:=K)){X:Type}{d:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hCvx:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (R C:K)(hC:0≤C)(hA:Box R A)(S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (m:Nat→Nat)(q:(n:Nat)→X→Fin (m n))(rep:(n:Nat)→Fin (m n)→X)(hQ:∀n i,Pmark.valid (fiberInd (q n) i))
 (e:Nat→K)(he:∀n,0≤e n)(he1:∀n,e n≤1)(he0:Conv e 0)
 (hNear:∀n x,CoordNear (e n) (embed x) (embed (rep n (q n x))))
 (lam:K)(hLam:0≤lam)(s0 Vmax:K)(hs0:0<s0)
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>actualHullFunctional P A (TupleSet (fun i=>embed (ys i)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=actualHullFunctional P A (TupleSet (fun i=>embed (ys i)));z*z))
 (hVar:∀n,let p:=pushWeight Pmark (q n)
    let ins:=fun z i=>stateInsert z (embed (rep n i))
    let G:=actualHullFunctional P A
    let v:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G
    s0*s0≤v∧v≤Vmax)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hAdmH:∀mu sig:K,0<sig→∀k,tupleAdmissible Pmark k (fun ys=>h (sig⁻¹*(actualHullFunctional P A (TupleSet (fun i=>embed (ys i)))-mu))))
 (B target:K)
 (hFinite:∀n,let p:=pushWeight Pmark (q n)
    let ins:=fun z i=>stateInsert z (embed (rep n i))
    let G:=actualHullFunctional P A
    let mu:=markedSingle sup p ins (fun _=>False) lam G
    let var:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-mu*mu
    let sig:=posRoot sup 2 var
    Bound B (markedSingle sup p ins (fun _=>False) lam (fun z=>h (sig⁻¹*(G z-mu)))-target)):
 let G:=actualHullFunctional P A
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=G (TupleSet (fun i=>embed (ys i)));z*z))
 let var:=sec-mu*mu
 let sig:=posRoot sup 2 var
 s0*s0≤var∧var≤Vmax∧
 Bound B (PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>embed (ys i)))-mu))))-target):=by
 dsimp
 let G:=actualHullFunctional P A
 let ins:=fun z x=>stateInsert z (embed x)
 let mu:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))*G (TupleSet (fun i=>embed (ys i)))))
 let var:=sec-mu*mu
 let sig:=posRoot sup 2 var
 let mn:=fun n=>markedSingle sup (pushWeight Pmark (q n)) (fun z i=>ins z (rep n i)) (fun _=>False) lam G
 let vn:=fun n=>markedSingle sup (pushWeight Pmark (q n)) (fun z i=>ins z (rep n i)) (fun _=>False) lam (fun z=>G z*G z)-mn n*mn n
 let sn:=fun n=>posRoot sup 2 (vn n)
 obtain ⟨hMu,hV⟩:=quantized_hull_moments_limit sup P A hAv hCvx hHull Pmark embed hEmbed R C hC hA S hSlice m q rep hQ e he he1 he0 hNear lam hLam hAdm1 hAdm2
 have hMu':Conv mn mu:=hMu
 have hV':Conv vn var:=hV
 have hLow:∀n,s0*s0≤vn n:=fun n=>(hVar n).1
 have hUp:∀n,vn n≤Vmax:=fun n=>(hVar n).2
 have hlower:=conv_le (fun _=>s0*s0) vn _ _ (conv_const _) hV' hLow
 have hupper:=conv_le vn (fun _=>Vmax) _ _ hV' (conv_const _) hUp
 obtain ⟨hSig,hSig0,hSn0⟩:=root_two_conv_lower sup vn var s0 hs0 hV' hLow
 have hSig':Conv sn sig:=hSig
 have hsig:0<sig:=by grind
 have hConvInv:Conv (fun n=>(sn n)⁻¹) sig⁻¹:=conv_inv_positive sn sig hsig hSig'
 have hInv0:∀n,0<(sn n)⁻¹:=fun n=>Field.IsOrdered.inv_pos_iff.mpr (by have h:=hSn0 n;grind)
 have hInvL:0<sig⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hsig
 let U:=s0⁻¹
 have hU:0<U:=Field.IsOrdered.inv_pos_iff.mpr hs0
 have hInv:∀n,Bound U (sn n)⁻¹:=by
   intro n;have h:=inverse_order s0 (sn n) hs0 (hSn0 n);have h0:=hInv0 n
   unfold Bound U;grind
 have hInvFinal:Bound U sig⁻¹:=by
   have h:=inverse_order s0 sig hs0 hSig0
   unfold Bound U;grind
 obtain ⟨M,hM,hG⟩:=hull_functional_bounded P A hAv hCvx hHull
 have hMn:∀n,Bound M (mn n):=fun n=>markedSingle_bound sup (pushWeight Pmark (q n)) (fun z i=>ins z (rep n i)) (fun _=>False)
    (push_weights_sum Pmark (q n) (hQ n)) (push_weight_nonneg Pmark (q n) (hQ n)) lam M hLam hM G hG
 have hMuB:Bound M mu:=by
   constructor
   · exact conv_le (fun _=> -M) mn _ _ (conv_const _) hMu' (fun n=>(hMn n).1)
   · exact conv_le mn (fun _=>M) _ _ hMu' (conv_const _) (fun n=>(hMn n).2)
 let F:=fun z=>h (sig⁻¹*(G z-mu))
 let Fn:=fun n z=>h ((sn n)⁻¹*(G z-mn n))
 let H:=U*(M+M)+mag (h 0)
 have hH:0≤H:=by
   have h1:=OrderedRing.mul_nonneg (Std.le_of_lt hU) (show 0≤M+M by grind)
   have h2:=mag_nonneg (h 0);unfold H;grind
 have hBoundTest:∀x,Bound (U*(M+M)) x→bounded H (h x):=by
   intro x hx
   have h1:=hLip 0 x
   have e:x-0=x:=by grind
   rw[e] at h1
   have h2:=bound_relax _ _ _ h1 (mag_le x _ hx)
   have h3:=bounded_add _ _ _ _ h2 (mag_bound (h 0))
   have he:h x-h 0+h 0=h x:=by grind
   rwa[he] at h3
 have hF:∀z,bounded H (F z):=by
   intro z;apply hBoundTest
   exact bound_product _ _ _ _ (Std.le_of_lt hU) (by grind) hInvFinal (bound_sub _ _ _ _ (hG z) hMuB)
 have hFn:∀n z,bounded H (Fn n z):=by
   intro n z;apply hBoundTest
   exact bound_product _ _ _ _ (Std.le_of_lt hU) (by grind) (hInv n) (bound_sub _ _ _ _ (hG z) (hMn n))
 have hAd:∀k,tupleAdmissible Pmark k (fun ys=>F (runTuple ins k (fun _=>False) ys)):=by
   intro k
   have e:(fun ys:Fin k→X=>F (runTuple ins k (fun _=>False) ys))=(fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>embed (ys i)))-mu))):=by
      funext ys;unfold F;rw[run_embedded_tuple]
   rw[e]
   exact hAdmH mu sig hsig k
 let err:=fun n=>2*e n*C*(d:K)
 have hErr:Conv err 0:=by
   have h:=conv_mul (fun _=>2*C*(d:K)) e _ _ (conv_const _) he0
   have heq:(fun n=>2*C*(d:K)*e n)=err:=by funext n;unfold err;grind
   rw[heq,show 2*C*(d:K)*0=0 by grind] at h;exact h
 have hUni:∀k eps,0<eps→∃N:Nat,∀n,N≤n→∀ys:Fin k→X,
   Bound eps (Fn n (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))-F (runTuple ins k (fun _=>False) ys)):=by
   intro k eps heps
   let den:=2*U+2*M+1
   have hDen:0<den:=by unfold den;grind
   let δ:=eps/den
   have hδ:0<δ:=by unfold δ;have h:=OrderedRing.mul_pos heps (Field.IsOrdered.inv_pos_iff.mpr hDen);grind
   obtain ⟨N1,hN1⟩:=hErr δ hδ
   obtain ⟨N2,hN2⟩:=hMu' δ hδ
   obtain ⟨N3,hN3⟩:=hConvInv δ hδ
   refine ⟨max N1 (max N2 N3),?_⟩
   intro n hn ys
   let g1:=G (runTuple ins k (fun _=>False) (fun i=>rep n (q n (ys i))))
   let g2:=G (runTuple ins k (fun _=>False) ys)
   have hg0:Bound (err n) (g1-g2):=actual_hull_tuple_near sup P A embed hEmbed R C hA S hSlice _ ys (e n) (he n) (he1 n) (fun i=>near_symm _ _ _ (hNear n (ys i)))
   have hErrn:=hN1 n (by omega)
   have hg:Bound δ (g1-g2):=bound_relax _ _ _ hg0 (by unfold Bound at hErrn;grind)
   have hmn:Bound δ (mn n-mu):=hN2 n (by omega)
   have hsn:Bound δ ((sn n)⁻¹-sig⁻¹):=hN3 n (by omega)
   have hGm:Bound (M+M) (g2-mu):=bound_sub _ _ _ _ (hG _) hMuB
   have hp1:=bound_product _ _ _ _ (Std.le_of_lt hU) (Std.le_of_lt hδ) (hInv n) hg
   have hmn':Bound δ (mu-mn n):=by unfold Bound at *;grind
   have hp2:=bound_product _ _ _ _ (Std.le_of_lt hU) (Std.le_of_lt hδ) (hInv n) hmn'
   have hp3:=bound_product _ _ _ _ (Std.le_of_lt hδ) (show 0≤M+M by grind) hsn hGm
   let x1:=(sn n)⁻¹*(g1-mn n)
   let x2:=sig⁻¹*(g2-mu)
   have heq:x1-x2=(sn n)⁻¹*(g1-g2)+(sn n)⁻¹*(mu-mn n)+((sn n)⁻¹-sig⁻¹)*(g2-mu):=by unfold x1 x2;grind
   have hB:Bound (U*δ+U*δ+δ*(M+M)) (x1-x2):=by rw[heq];exact bound_add _ _ _ _ (bound_add _ _ _ _ hp1 hp2) hp3
   have hDenEq:δ*den=eps:=by unfold δ;have h:=Field.mul_inv_cancel (show den≠0 by grind);grind
   have hSmall:U*δ+U*δ+δ*(M+M)≤eps:=by unfold den at hDenEq;grind
   have hB':Bound eps (x1-x2):=bound_relax _ _ _ hB hSmall
   exact bound_relax _ _ _ (hLip x2 x1) (mag_le _ _ hB')
 have hTest:=quantized_normal_bound_limit sup Pmark ins (fun _=>False) m q rep hQ lam H hLam hH F Fn hF hFn hAd hUni (fun _=>B) B target (conv_const B) hFinite
 have he:(fun k=>tupleAverage Pmark k (fun ys=>F (runTuple ins k (fun _=>False) ys)))=
    (fun k=>tupleAverage Pmark k (fun ys=>h (sig⁻¹*(G (TupleSet (fun i=>embed (ys i)))-mu)))):=by funext k;congr 1;funext ys;unfold F;rw[run_embedded_tuple]
 rw[he] at hTest
 exact ⟨hlower,hupper,hTest⟩
end R141StandardizedHullLimit
#print axioms R141StandardizedHullLimit.standardized_hull_test_limit

