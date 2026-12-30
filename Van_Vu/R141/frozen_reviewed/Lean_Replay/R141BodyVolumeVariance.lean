
import R141LocalVolumeVariance
namespace R141BodyVolumeVariance
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
def pullbackVolume {X Y:Type}(P:Expectation X K)(embed:X→Y):Volume Y K where
 toDomain:={
   valid:=fun f=>P.valid (fun x=>f (embed x))
   const:=fun c=>P.const c
   add:=fun _f _g hf hg=>P.add _ _ hf hg
   scale:=fun _c _f hf=>P.scale _ _ hf
   mul:=fun _f _g hf hg=>P.mul _ _ hf hg}
 I:=fun f=>P.E (fun x=>f (embed x))
 linear_add:=fun _f _g hf hg=>P.linear_add _ _ hf hg
 linear_scale:=fun _c _f hf=>P.linear_scale _ _ hf
 monotone:=fun _f _g hf hg h=>P.monotone _ _ hf hg (fun x=>h (embed x))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pullback_indicator {X Y:Type}(_P:Expectation X K)(embed:X→Y)(B:Y→Prop):
 (fun x=>indicator (K:=K) B (embed x))=indicator (fun x=>B (embed x)):=by
 funext x
 classical
 by_cases h:B (embed x)
 · rw[ind_eq_one _ _ h,ind_eq_one (fun x=>B (embed x)) x h]
 · rw[ind_eq_zero _ _ h,ind_eq_zero (fun x=>B (embed x)) x h]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pullback_valid_indicator {X Y:Type}(P:Expectation X K)(embed:X→Y)(B:Y→Prop)
 (h:P.valid (indicator (fun x=>B (embed x)))):(pullbackVolume P embed).valid (indicator B):=by
 change P.valid (fun x=>indicator B (embed x))
 rw[pullback_indicator P embed B]
 exact h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pullback_vol {X Y:Type}(P:Expectation X K)(embed:X→Y)(B:Y→Prop):
 vol (pullbackVolume P embed) B=P.E (indicator (fun x=>B (embed x))) :=by
 change P.E (fun x=>indicator B (embed x))=P.E (indicator (fun x=>B (embed x)))
 rw[pullback_indicator P embed B]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reachable_hull_inside {d:Nat}(A S:V (K:=K) d→Prop)(hA:Convex A)(hS:Reach A S):
 ∀x,Hull S x→A x:=by
 obtain ⟨n,xs,hEq,hXs⟩:=hS
 intro x hx
 induction hx with
 |base h=>rw[hEq] at h;obtain ⟨i,rfl⟩:=h;exact hXs i
 |convex ht ht1 _ _ ihx ihy=>exact hA _ _ _ ht ht1 ihx ihy
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_hull_convex {d:Nat}(S:V (K:=K) d→Prop):Convex (Hull S):=by
 intro x y t ht ht1 hx hy;exact Hull.convex ht ht1 hx hy
end R141BodyVolumeVariance
#print axioms R141BodyVolumeVariance.pullbackVolume

namespace R141BodyVolumeVariance
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem continuous_body_volume_variance_lower (sup:SupExists (K:=K)){A:Type}{d n:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))
 (hHullM:∀k (ys:Fin k→{x:V (K:=K) d // Body normal off x}),M.valid (Hull (TupleSet (fun i=>(ys i).val))))
 (Pmark:Expectation {x:V (K:=K) d // Body normal off x} K)
 (hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B x.val)))
 (hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B x.val))=M.vol B)
 (x0:{x:V (K:=K) d // Body normal off x})
 (hBall:∀eps (c:{x:V (K:=K) d // Body normal off x}),Pmark.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (S:SliceVolumeModel d K (R+(d:K)) C)(MS:SliceAgreement M (R+(d:K)) C S)
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(hu:∀i,∃j,u i j≠0)
 (t lam:K)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (η:Fin n→K)(hη:∀i,0<η i)(hInner:∀i,ContainsBox (η i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x))
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z)):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let mean:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z))
 (n:K)*t*t*(v*qProb)*(v*qProb)*c≤sec-mean*mean:=by
 dsimp
 let A0:=Body normal off
 let X:Type:={x:V (K:=K) d // A0 x}
 let embed:=fun x:X=>x.val
 let P:=pullbackVolume Pmark embed
 have hCvx:Convex A0:=body_convex normal off
 have hAgree:∀B,M.valid B→(∀z,B z→A0 z)→P.valid (indicator B)∧vol P B=M.vol B:=by
   intro B hV hSub
   exact ⟨pullback_valid_indicator Pmark embed B (hMarkValid B hV),by unfold P;rw[pullback_vol];exact hMarkVol B hV hSub⟩
 have hHull:∀Q,Reach A0 Q→P.valid (indicator (Hull Q)):=by
   intro Q hQ
   obtain ⟨k,xs,hEq,hA⟩:=hQ
   let ys:Fin k→X:=fun i=>⟨xs i,hA i⟩
   have hEq':Q=TupleSet (fun i=>(ys i).val):=hEq
   rw[hEq']
   exact pullback_valid_indicator Pmark embed _ (hMarkValid _ (hHullM k ys))
 have hReach:∀k (ys:Fin k→X),Reach A0 (TupleSet (fun i=>(ys i).val)):=fun k ys=>⟨k,_,rfl,fun i=>(ys i).property⟩
 have hSub:∀k (ys:Fin k→X) x,Hull (TupleSet (fun i=>(ys i).val)) x→A0 x:=fun k ys=>reachable_hull_inside A0 _ hCvx (hReach k ys)
 have hEq:∀k (ys:Fin k→X),actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val))=M.vol (Hull (TupleSet (fun i=>(ys i).val))):=by
   intro k ys
   rw[actualHullFunctional_eq P A0 _ (hReach k ys)]
   exact (hAgree _ (hHullM k ys) (hSub k ys)).2
 have hS:∀k (ys:Fin k→X),vol P (Hull (TupleSet (fun i=>(ys i).val)))=S.vol (Hull (TupleSet (fun i=>(ys i).val))):=by
   intro k ys
   rw[(hAgree _ (hHullM k ys) (hSub k ys)).2]
   apply MS.equal _ (hHullM k ys) (finite_hull_convex _)
   intro x hx i
   have h:=hBox x (hSub k ys x hx) i
   have hd:=nat_nonnegative (K:=K) d
   unfold Bound at *
   grind
 have hE1:∀k,(fun ys:Fin k→X=>actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val)))=(fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val)))):=fun k=>funext (hEq k)
 have hE2:∀k,(fun ys:Fin k→X=>let z:=actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val));z*z)=(fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z):=by
   intro k;funext ys;rw[hEq]
 have hAdm1':∀k,tupleAdmissible Pmark k (fun ys=>actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val))):=by intro k;rw[hE1 k];exact hAdm1 k
 have hAdm2':∀k,tupleAdmissible Pmark k (fun ys=>let z:=actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val));z*z):=by intro k;rw[hE2 k];exact hAdm2 k
 have h:=R141LocalVolumeVariance.continuous_mark_uniform_variance_lower sup hd M L P normal off hAv hAgree R C hR hC hBox hHull Pmark hMarkValid hMarkVol x0 hBall S hS u a hu t lam ht hLam hLT hCap D η hη hInner hDis hAdm1' hAdm2'
 dsimp at h
 have e1:(fun k=>tupleAverage Pmark k (fun ys=>actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val))))=(fun k=>tupleAverage Pmark k (fun ys=>M.vol (Hull (TupleSet (fun i=>(ys i).val))))):=by funext k;rw[hE1 k]
 have e2:(fun k=>tupleAverage Pmark k (fun ys=>let z:=actualHullFunctional P A0 (TupleSet (fun i=>(ys i).val));z*z))=(fun k=>tupleAverage Pmark k (fun ys=>let z:=M.vol (Hull (TupleSet (fun i=>(ys i).val)));z*z)):=by funext k;rw[hE2 k]
 rw[e1,e2] at h
 exact h
end R141BodyVolumeVariance
#print axioms R141BodyVolumeVariance.continuous_body_volume_variance_lower

