import R141FixedHullGrowth
import R141NestedSamples
import R141SignatureHullNormal
import R141HullVarianceLimit
namespace R141ContinuousFixedGrowth
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141LocalizationMoments R141FixedGatedMoments R141FixedMarkedEvents R141PolarMain R141PolarGeometry R141CapCutVolume R141FixedHullGrowth R141NestedSamples R141QuantizedMarks R141CapSignatureQuantization R141HullVarianceLimit R141SignatureHullNormal R141BodyVolumeVariance SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prefix_relation {X:Type}(R:X→X→Prop)(r k:Nat)(xs ys:Fin (k+r)→X)(h:∀i,R (xs i) (ys i)):
 ∀i,R (prefixTuple r k xs i) (prefixTuple r k ys i):=by
 induction r with
 |zero=>intro i;exact Fin.elim0 i
 |succ r ih=>
   intro i;refine Fin.cases ?_ (fun j=>?_) i
   · exact h 0
   · exact ih (fun i=>xs i.succ) (fun i=>ys i.succ) (fun i=>h i.succ) j
noncomputable def hullGrowthTerm {X:Type}{d:Nat}(P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(embed:X→V (K:=K) d)(r k:Nat)(xs:Fin (k+r)→X):K:=
 let G:=actualHullFunctional P A
 let g:=G (TupleSet (fun i=>embed (xs i)))-G (TupleSet (fun i=>embed (prefixTuple r k xs i)))
 g*g
theorem hull_growth_near_bound (sup:SupExists (K:=K)){X:Type}{d:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hCvx:Convex A)(hA1:vol P A=1)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (R C:K)(hBox:Box R A)(S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (r k:Nat)(xs ys:Fin (k+r)→X)(e:K)(he:0≤e)(he1:e≤1)(hNear:∀i,CoordNear e (embed (xs i)) (embed (ys i))):
 Bound (16*e*C*(d:K)) (hullGrowthTerm P A embed r k xs-hullGrowthTerm P A embed r k ys):=by
 let G:=actualHullFunctional P A
 have h1:=actual_hull_tuple_near sup P A embed hEmbed R C hBox S hSlice xs ys e he he1 hNear
 have hPre:=prefix_relation (fun x y=>CoordNear e (embed x) (embed y)) r k xs ys hNear
 have h2:=actual_hull_tuple_near sup P A embed hEmbed R C hBox S hSlice (prefixTuple r k xs) (prefixTuple r k ys) e he he1 hPre
 rw[run_embedded_tuple,run_embedded_tuple] at h1 h2
 let a:=G (TupleSet (fun i=>embed (xs i)))
 let b:=G (TupleSet (fun i=>embed (prefixTuple r k xs i)))
 let c:=G (TupleSet (fun i=>embed (ys i)))
 let z:=G (TupleSet (fun i=>embed (prefixTuple r k ys i)))
 have hB:∀T,Bound (1:K) (G T):=by
   intro T
   have hBound:=hull_functional_bounded P A hAv hCvx hHull
   -- use exact local volume bound from reachable hull
   by_cases h:Reach A T
   · unfold G;rw[actualHullFunctional_eq _ _ _ h]
     have hU:=vol_mono P _ _ (hHull T h) hAv (reachable_hull_inside A T hCvx h)
     rw[hA1] at hU
     have hN:=vol_nonneg P _ (hHull T h)
     unfold Bound;grind
   · unfold G actualHullFunctional;rw[if_neg h];unfold Bound;grind
 have hA:=hB (TupleSet (fun i=>embed (xs i)))
 have hBB:=hB (TupleSet (fun i=>embed (prefixTuple r k xs i)))
 have hC:=hB (TupleSet (fun i=>embed (ys i)))
 have hZ:=hB (TupleSet (fun i=>embed (prefixTuple r k ys i)))
 change Bound 1 a at hA
 change Bound 1 b at hBB
 change Bound 1 c at hC
 change Bound 1 z at hZ
 change Bound (2*e*C*(d:K)) (a-c) at h1
 change Bound (2*e*C*(d:K)) (b-z) at h2
 have hdiff:Bound (4*e*C*(d:K)) ((a-b)-(c-z)):=by unfold Bound at *;grind
 have hs:Bound 4 ((a-b)+(c-z)):=by unfold Bound at *;grind
 have hB0:0≤4*e*C*(d:K):=by unfold Bound at hdiff;grind
 have hProd:=bound_product _ _ (4*e*C*(d:K)) 4 hB0 (by grind) hdiff hs
 change Bound (16*e*C*(d:K)) ((a-b)*(a-b)-(c-z)*(c-z))
 have hEq1:(4*e*C*(d:K))*4=16*e*C*(d:K):=by grind
 have hEq2:((a-b)-(c-z))*((a-b)+(c-z))=(a-b)*(a-b)-(c-z)*(c-z):=by grind
 rwa[hEq1,hEq2] at hProd
set_option maxHeartbeats 1000000 in
theorem actual_continuous_fixed_growth (sup:SupExists (K:=K)){X:Type}{d m q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hCvx:Convex A)
 (R C C':K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (S:SliceVolumeModel d K (R+(d:K)) C')
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hPA:P.valid (indicator A))(hA1:vol P A=1)(hOne:P.I (fun _=>1)=1)
 (hD:∀i,P.valid (indicator (net.D i)))(hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (hSlice:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (N:Nat→Nat)(Q:(n:Nat)→X→Fin (N n))(rep:(n:Nat)→Fin (N n)→X)(hQ:∀n i,Pmark.valid (fiberInd (Q n) i))
 (e:Nat→K)(he:∀n,0≤e n)(he1:∀n,e n≤1)(he0:Conv e 0)(hNear:∀n x,CoordNear (e n) (embed x) (embed (rep n (Q n x))))
 (hSD:∀n i x,net.D i (embed (rep n (Q n x)))↔net.D i (embed x))
 (hST:∀n i j x,net.test i j (embed (rep n (Q n x)))↔net.test i j (embed x))
 (r k:Nat)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i j,rate i≤(r:K)*Pmark.E (indicator (fun x=>net.test i j (embed x))))
 (hTopRate:∀i,net.level i=J→topRate≤rate i)
 (hAdm:tupleAdmissible Pmark (k+r) (hullGrowthTerm P A embed r k)):
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun x=>capFirstBudget P net.D w wTop (embed x)
 tupleAverage Pmark (k+r) (hullGrowthTerm P A embed r k)≤
 (k:K)*Pmark.E (fun x=>a x*a x)+(k:K)*(k:K)*(Pmark.E a*Pmark.E a):=by
 dsimp
 classical
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun x=>capFirstBudget P net.D w wTop (embed x)
 let B:K:=(k:K)*Pmark.E (fun x=>a x*a x)+(k:K)*(k:K)*(Pmark.E a*Pmark.E a)
 let f:=hullGrowthTerm P A embed r k
 let fq:=fun j (xs:Fin (k+r)→X)=>f (fun i=>rep j (Q j (xs i)))
 let E:=fun j=>tupleAverage Pmark (k+r) (fq j)
 have hF:∀j,tupleAdmissible Pmark (k+r) (fq j):=fun j=>(quantized_tuple_exact Pmark (Q j) (hQ j) (k+r) (fun xs=>f (fun i=>rep j (xs i)))).1
 have hEB:∀j,E j≤B:=by
   intro j
   let p:=pushWeight Pmark (Q j)
   have hp:=push_weights_sum Pmark (Q j) (hQ j)
   have hp0:=push_weight_nonneg Pmark (Q j) (hQ j)
   have hTest':∀i l,rate i≤(r:K)*hitMass p (fun z=>embed (rep j z)) (net.test i l):=by
     intro i l
     unfold p
     rw[signature_hit_mass Pmark embed (Q j) (rep j) (hQ j) (net.test i l) (hST j i l)]
     exact hTest i l
   have hG:=actual_fixed_hull_growth sup M A hAv hCvx R C hR hC hBox F MF t ht htA hTop net i0 P hOne hD hHull p (fun z=>embed (rep j z)) hp hp0 (fun i=>hEmbed (rep j i)) r k hq rate topRate ha hRate hTest' hTopRate
   have hEq: E j=finiteTupleAverage p (k+r) (fun xs=>f (fun i=>rep j (xs i))):=(quantized_tuple_exact Pmark (Q j) (hQ j) (k+r) (fun xs=>f (fun i=>rep j (xs i)))).2
   have hEq2:(fun xs:Fin (k+r)→Fin (N j)=>f (fun i=>rep j (xs i)))=
     (fun xs=>let G:=actualHullFunctional P A
              let ins:=fun z i=>stateInsert z (embed (rep j i))
              let b:=G (runTuple ins (k+r) (fun _=>False) xs)-G (runTuple ins r (fun _=>False) (prefixTuple r k xs))
              b*b):=by
     funext xs
     unfold f hullGrowthTerm
     rw[prefix_map (rep j)]
     dsimp only
     rw[run_embedded_tuple (fun i=>embed (rep j i)),run_embedded_tuple (fun i=>embed (rep j i))]
   rw[hEq,hEq2,finite_nested_growth_exact]
   have hSig:∀x,a (rep j (Q j x))=a x:=(cap_budget_signature P net.D w wTop embed (Q j) (rep j) (hSD j)).1
   have hA:=invariant_pushforward Pmark (Q j) (rep j) (hQ j) a hSig
   have hA2:=invariant_pushforward Pmark (Q j) (rep j) (hQ j) (fun x=>a x*a x) (fun x=>by rw[hSig x])
   change _≤(k:K)*Pmark.E (fun x=>a x*a x)+(k:K)*(k:K)*(Pmark.E a*Pmark.E a)
   rw[hA.2,hA2.2]
   exact hG
 have hErr:Conv (fun n=>16*e n*C'*(d:K)) 0:=by
   have h:=conv_mul (fun _=>16*C'*(d:K)) e _ _ (conv_const _) he0
   have heq:(fun n=>16*C'*(d:K)*e n)=(fun n=>16*e n*C'*(d:K)):=by funext n;grind
   have heq0:16*C'*(d:K)*0=0:=by grind
   rw[heq,heq0] at h
   exact h
 have hConv:Conv E (tupleAverage Pmark (k+r) f):=by
   intro eps heps
   obtain ⟨l,hl⟩:=hErr eps heps
   refine ⟨l,fun j hj=>?_⟩
   have hB:=tuple_diff_bound Pmark (k+r) (fq j) f (hF j) hAdm (16*e j*C'*(d:K)) (fun xs=>
    hull_growth_near_bound sup P A hPA hCvx hA1 hHull embed hEmbed R C' hBox S hSlice r k _ xs (e j) (he j) (he1 j) (fun i=>near_symm _ _ _ (hNear j (xs i))))
   have h:=hl j hj
   exact bound_relax _ _ _ hB (by unfold Bound at h;grind)
 exact conv_le E (fun _=>B) _ _ hConv (conv_const B) hEB
end R141ContinuousFixedGrowth
#print axioms R141ContinuousFixedGrowth.hull_growth_near_bound

#print axioms R141ContinuousFixedGrowth.actual_continuous_fixed_growth

