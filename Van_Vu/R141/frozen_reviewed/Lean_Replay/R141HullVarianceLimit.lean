
import R141ReachableMarkBounds
import R141CapCutVolume
namespace R141HullVarianceLimit
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem run_embedded_tuple {X:Type}{d n:Nat}(embed:X→V (K:=K) d)(xs:Fin n→X):
 runTuple (fun z x=>stateInsert z (embed x)) n (fun _=>False) xs=TupleSet (fun i=>embed (xs i)):=by
 rw[runTuple_map]
 funext x;apply propext
 rw[runTuple_state]
 constructor
 · intro h;rcases h with h|h
   · exact False.elim h
   · exact h
 · intro h;exact Or.inr h
theorem actual_hull_tuple_near (sup:SupExists (K:=K)){X:Type}{d n:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (R C:K)(hA:Box R A)(S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (xs ys:Fin n→X)(e:K)(he:0≤e)(he1:e≤1)(hNear:∀i,CoordNear e (embed (xs i)) (embed (ys i))):
 Bound (2*e*C*(d:K))
 ((actualHullFunctional P A) (runTuple (fun z x=>stateInsert z (embed x)) n (fun _=>False) xs)-
  (actualHullFunctional P A) (runTuple (fun z x=>stateInsert z (embed x)) n (fun _=>False) ys)):=by
 rw[run_embedded_tuple,run_embedded_tuple]
 have hx:Reach A (TupleSet (fun i=>embed (xs i))) := ⟨n,_,rfl,fun i=>hEmbed (xs i)⟩
 have hy:Reach A (TupleSet (fun i=>embed (ys i))) := ⟨n,_,rfl,fun i=>hEmbed (ys i)⟩
 rw[actualHullFunctional_eq P A _ hx,actualHullFunctional_eq P A _ hy,hSlice,hSlice]
 exact hull_volume_lipschitz sup R C S (fun i=>embed (xs i)) (fun i=>embed (ys i)) e he he1
   (fun i=>hA _ (hEmbed (xs i))) (fun i=>hA _ (hEmbed (ys i))) hNear
theorem quantized_hull_variance_limit (sup:SupExists (K:=K)){X:Type}{d:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hCvx:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (R C:K)(hC:0≤C)(hA:Box R A)(S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (m:Nat→Nat)(q:(n:Nat)→X→Fin (m n))(rep:(n:Nat)→Fin (m n)→X)(hQ:∀n i,Pmark.valid (fiberInd (q n) i))
 (e:Nat→K)(he:∀n,0≤e n)(he1:∀n,e n≤1)(he0:Conv e 0)
 (hNear:∀n x,CoordNear (e n) (embed x) (embed (rep n (q n x))))
 (lam:K)(hLam:0≤lam)(v:K)
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>actualHullFunctional P A (TupleSet (fun i=>embed (ys i)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=actualHullFunctional P A (TupleSet (fun i=>embed (ys i)));z*z))
 (hFinite:∀n,let p:=pushWeight Pmark (q n)
    let ins:=fun z i=>stateInsert z (embed (rep n i))
    let G:=actualHullFunctional P A
    v≤markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-
       markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G):
 let G:=actualHullFunctional P A
 let a:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))))
 let b:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=G (TupleSet (fun i=>embed (ys i)));z*z))
 v≤b-a*a:=by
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
 have hL:=conv_le (fun _=>v) _ _ _ (conv_const v) hConv hFinite
 have e1:(fun k=>tupleAverage Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)))=(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i))))):=by
   funext k;congr 1;funext ys;rw[run_embedded_tuple]
 have e2:(fun k=>tupleAverage Pmark k (fun ys=>G (runTuple ins k (fun _=>False) ys)*G (runTuple ins k (fun _=>False) ys)))=(fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>embed (ys i)))*G (TupleSet (fun i=>embed (ys i))))):=by
   funext k;congr 1;funext ys;rw[run_embedded_tuple]
 rw[e1,e2] at hL
 exact hL
end R141HullVarianceLimit
#print axioms R141HullVarianceLimit.quantized_hull_variance_limit

