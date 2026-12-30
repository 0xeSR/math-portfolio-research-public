
import R141CapVarianceCells
import R141PoissonFiniteExpectationVariance
namespace R141ReachableMarkBounds
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141PoissonMarked R141PoissonCovariance R141HullContinuity R141FiniteHullSeparation R141HullLocalization R141CapVarianceCells R141AffineVarianceCells R141RobustHullCells R141AffineFrame R141WetUpper R141MarkedEmptiness R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem iter_reachable_mono {S:Type}{m:Nat}(p:Fin m→K)(hp0:∀i,0≤p i)(act:S→Fin m→S)
 (R:S→Prop)(hR:∀s,R s→∀i,R (act s i))(f g:S→K)(hfg:∀s,R s→f s≤g s)(n:Nat):
 ∀s,R s→iterStep (markStep p act) n f s≤iterStep (markStep p act) n g s:=by
 induction n with
 |zero=>exact hfg
 |succ n ih=>
   intro s hs
   simp only[iterStep,markStep]
   exact R141Packing.sum_le _ _ (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (ih _ (hR s hs i)) (hp0 i))
theorem marked_reachable_mono {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(hp:sumV p=1)(hp0:∀i,0≤p i)(act:S→Fin m→S)
 (R:S→Prop)(hR:∀s,R s→∀i,R (act s i))(s:S)(hs:R s)(L:K)(hL:0≤L)
 (f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g)(hfg:∀s,R s→f s≤g s):
 markedSingle sup p act s L f≤markedSingle sup p act s L g:=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 unfold markedSingle
 apply poisson_expectation_mono sup L (A+B) hL (by grind)
 · intro n;exact bound_relax _ _ _ (iterStep_bound p act hp hp0 n f A hf s) (by grind)
 · intro n;exact bound_relax _ _ _ (iterStep_bound p act hp hp0 n g B hg s) (by grind)
 · exact fun n=>iter_reachable_mono p hp0 act R hR f g hfg n s hs
def Reach {X:Type}(A:X→Prop)(S:X→Prop):Prop:=
 ∃n:Nat,∃xs:Fin n→X,S=(fun x=>∃i,xs i=x)∧∀j,A (xs j)
theorem reach_empty {X:Type}(A:X→Prop):Reach A (fun _=>False):=by
 refine ⟨0,fun i=>Fin.elim0 i,?_,fun i=>Fin.elim0 i⟩
 funext x;apply propext;constructor
 · exact False.elim
 · intro h;obtain ⟨i,_⟩:=h;exact Fin.elim0 i
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reach_insert {d:Nat}(A:V (K:=K) d→Prop)(S:V (K:=K) d→Prop)(x:V (K:=K) d)(hS:Reach A S)(hx:A x):
 Reach A (stateInsert S x):=by
 obtain ⟨n,xs,hEq,hA⟩:=hS
 let ys:=appendTuple xs x
 have hAll:∀j,A (ys j):=by
   intro j
   refine Fin.lastCases ?_ (fun i=>?_) j
   · simpa[ys,appendTuple] using hx
   · simpa[ys,appendTuple] using hA i
 refine ⟨n+1,ys,?_,hAll⟩
 change stateInsert S x=TupleSet ys
 have hEq':S=TupleSet xs:=hEq
 rw[hEq'];exact (append_tuple_set xs x).symm
end R141ReachableMarkBounds
#print axioms R141ReachableMarkBounds.marked_reachable_mono
#print axioms R141ReachableMarkBounds.reach_insert

namespace R141ReachableMarkBounds
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141PoissonMarked R141PoissonCovariance R141HullContinuity R141FiniteHullSeparation R141HullLocalization R141CapVarianceCells R141AffineVarianceCells R141RobustHullCells R141AffineFrame R141WetUpper R141MarkedEmptiness R141MarkedOccupancy R141ScaleExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_marked_cap_gain_mean (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(Lvol:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→P.valid (indicator B)∧vol P B=M.vol B)
 (A:V (K:=K) d→Prop)(F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)
 (p:Fin m→K)(marks:Fin m→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)(hA:∀i,A (marks i))(hxA:A x)
 (r e:K)(hr:0<r)(he:0<e)(her:e≤r)(hSmall:2*(d:K)*e<r)
 (hx:Located F g (Cell (lowCorner (localNormal F u) (8*r)) e) x)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (G:(V (K:=K) d→Prop)→K)(hG:UniformlyBounded G)(hGeom:∀S,Reach A S→G S=vol P (Hull S))
 (lam c C:K)(hLam:0≤lam)(hc:0<c)(hC:0≤C)
 (hForbidden:hitMass p marks (forbiddenLow A u (dot u g-(2*r)*lOne (localNormal F u)))*lam≤C)
 (hRequired:∀i,c≤hitMass p marks (oldAxisCells F g r e i)*lam):
 (Lvol.factor F*power (e/2) d)*((SeriesValue sup C (fun _=>1))⁻¹*power (c/(1+c)) (d+d))≤
 markedSingle sup p (fun z i=>stateInsert z (marks i)) (fun _=>False) lam (fun z=>G (stateInsert z x)-G z):=by
 let B:=forbiddenLow A u (dot u g-(2*r)*lOne (localNormal F u))
 let E:=oldAxisCells F g r e
 let Occ:=Occupancy B E
 let a:=Lvol.factor F*power (e/2) d
 let gain:=(fun z=>G (stateInsert z x)-G z)
 have hF:∀i y,B y→¬E i y:=by
   intro i y hy hyE
   have h:=all_old_cell_above F g u r e hr (by grind) her i y hyE
   have hf:=hy.2
   grind
 have hdK:1≤(d:K):=by
   cases d with
   |zero=>omega
   |succ d=>have h:=nat_nonnegative (K:=K) d;grind
 have h2e:2*e<r:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hdK (show 0≤2*e by grind)
   grind
 have hE:=old_axis_cells_disjoint F g r e hr h2e
 have hProb:=occupancy_uniform_lower sup p marks lam hp hp0 hLam B E hF hE c C hc hC hForbidden hRequired
 have ha:0<a:=OrderedRing.mul_pos (Lvol.positive F) (R141PoissonAnalytic.power_positive _ (by grind) _)
 have hOcc:UniformlyBounded (indicator (K:=K) Occ):=indicator_ub Occ
 have hGain:UniformlyBounded gain:=by
   obtain ⟨b,hb0,hb⟩:=hG
   refine ⟨b+b,by grind,?_⟩
   intro z
   have h:=bounded_add b b _ _ (hb (stateInsert z x)) (bounded_neg b _ (hb z))
   have he:gain z=G (stateInsert z x)+ -G z:=by unfold gain;grind
   rw[he];exact h
 have hPoint:∀z,Reach A z→a*indicator Occ z≤gain z:=by
   intro z hz
   have hz' :=reach_insert A z x hz hxA
   have hGeo:=hGeom z hz
   have hGeo':=hGeom (stateInsert z x) hz'
   have hMon:=P.monotone _ _ (hHull z hz) (hHull _ hz') (fun y=>by
     classical
     by_cases h:Hull z y
     · have h1:Hull (stateInsert z x) y:=hull_insert z x y h
       rw[ind_eq_one _ _ h,ind_eq_one _ _ h1];grind
     · rw[ind_eq_zero _ _ h];exact ind_pos _ _)
   have hNonneg:0≤gain z:=by unfold gain vol at *;grind
   classical
   by_cases h:Occ z
   · rw[ind_eq_one _ _ h]
     obtain ⟨n,xs,hEq,hA'⟩:=hz
     have hEq':z=TupleSet xs:=hEq
     have hH:=hHull z ⟨n,xs,hEq,hA'⟩
     rw[hEq'] at hH
     have hN:=hHull _ hz'
     rw[hEq'] at hN
     have hOcc' :Occupancy B E (TupleSet xs):=by rwa[←hEq']
     have hVal:=cap_occupancy_volume_gain sup hd M Lvol P hAgree A F g u x hu xs hA' r e hr he her hSmall hOcc' hx hH hN
     unfold gain
     rw[hGeo,hGeo',hEq']
     have he:a*1=a:=by grind
     rw[he]
     exact hVal
   · rw[ind_eq_zero _ _ h]
     grind
 have hMono:=marked_reachable_mono sup p hp hp0 (fun z i=>stateInsert z (marks i)) (Reach A)
   (fun z hz i=>reach_insert A z (marks i) hz (hA i)) (fun _=>False) (reach_empty A) lam hLam
   (fun z=>a*indicator Occ z) gain (ub_scale a _ hOcc) hGain hPoint
 rw[markedSingle_scale sup p _ _ hp hp0 lam hLam a _ hOcc] at hMono
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hProb (Std.le_of_lt ha)
 exact Std.le_trans hMul hMono
end R141ReachableMarkBounds
#print axioms R141ReachableMarkBounds.finite_marked_cap_gain_mean

namespace R141ReachableMarkBounds
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141PoissonMarked R141HullContinuity R141FiniteHullSeparation R141HullLocalization R141CapVarianceCells R141AffineVarianceCells R141RobustHullCells R141AffineFrame R141WetUpper
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def actualHullFunctional {d:Nat}(P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(S:V (K:=K) d→Prop):K:=
 open Classical in if Reach A S then vol P (Hull S) else 0
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem actualHullFunctional_eq {d:Nat}(P:Volume (V (K:=K) d) K)(A S:V (K:=K) d→Prop)(hS:Reach A S):
 actualHullFunctional P A S=vol P (Hull S):=by unfold actualHullFunctional;rw[if_pos hS]
theorem hull_functional_bounded {d:Nat}(P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)
 (hAv:P.valid (indicator A))(hA:Convex A)(hHull:∀S,Reach A S→P.valid (indicator (Hull S))):
 UniformlyBounded (actualHullFunctional P A):=by
 have hVol:0≤vol P A:=vol_nonneg P A hAv
 refine ⟨vol P A,hVol,?_⟩
 intro S
 by_cases h:Reach A S
 · rw[actualHullFunctional_eq P A S h]
   have hSub:∀x,Hull S x→A x:=by
     obtain ⟨n,xs,hS,hXs⟩:=h
     intro x hx
     induction hx with
     |base hX=>
       rw[hS] at hX
       obtain ⟨i,hi⟩:=hX
       rw[←hi];exact hXs i
     |convex ht ht1 _ _ ihx ihy=>exact hA _ _ _ ht ht1 ihx ihy
   have hU:=P.monotone _ _ (hHull S h) hAv (fun x=>by
     classical
     by_cases hx:Hull S x
     · rw[ind_eq_one _ _ hx,ind_eq_one _ _ (hSub x hx)];exact Std.le_refl _
     · rw[ind_eq_zero _ _ hx];exact ind_pos _ _)
   have h0:=vol_nonneg P (Hull S) (hHull S h)
   unfold bounded vol at *
   grind
 · unfold actualHullFunctional
   rw[if_neg h]
   unfold bounded
   grind
end R141ReachableMarkBounds
#print axioms R141ReachableMarkBounds.hull_functional_bounded

namespace R141ReachableMarkBounds
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141PoissonMarked R141HullContinuity R141FiniteHullSeparation R141HullLocalization R141CapVarianceCells R141AffineVarianceCells R141RobustHullCells R141AffineFrame R141WetUpper R141MarkedEmptiness R141Gram R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_mark_disjoint_mean_square {X:Type}{m n:Nat}
 (p:Fin m→K)(hp0:∀i,0≤p i)(marks:Fin m→X)(U:Fin n→X→Prop)
 (hDis:∀i j,i≠j→∀x,U i x→¬U j x)
 (g:Fin m→K)(a b:K)(ha:0≤a)
 (hGain:∀i j,U i (marks j)→a≤g j)
 (hMass:∀i,b≤hitMass p marks (U i)):
 (n:K)*a*a*b≤sumV (fun j=>p j*(g j*g j)):=by
 have hPt:∀j,sumV (fun i=>a*a*indicator (K:=K) (U i) (marks j))≤g j*g j:=by
   intro j
   classical
   by_cases h:∃i,U i (marks j)
   · obtain ⟨i,hi⟩:=h
     have hS:=sum_ind_disjoint (K:=K) U (fun _=>True) (marks j) (fun _ _=>True.intro) (fun i j hij hi=>hDis i j hij _ hi)
     rw[ind_eq_one _ _ True.intro] at hS
     rw[sumV_scale]
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hS (sq_nonneg a)
     unfold sq at h1
     have hG:=hGain i j hi
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hG ha
     have h3:=OrderedRing.mul_le_mul_of_nonneg_left hG (show 0≤g j by grind)
     grind
   · have he:(fun i=>a*a*indicator (K:=K) (U i) (marks j))=(fun _:Fin n=>0):=by
       funext i;rw[ind_eq_zero _ _ (fun h'=>h ⟨i,h'⟩)];grind
     rw[he,sum_zero]
     exact sq_nonneg (g j)
 have hPt2:=R141Packing.sum_le (fun j=>p j*sumV (fun i=>a*a*indicator (K:=K) (U i) (marks j))) (fun j=>p j*(g j*g j)) (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (hPt j) (hp0 j))
 have he:(fun j=>p j*sumV (fun i=>a*a*indicator (K:=K) (U i) (marks j)))=
    (fun j=>sumV (fun i=>a*a*(p j*indicator (K:=K) (U i) (marks j)))):=by
   funext j;rw[sumV_scale]
   symm
   rw[sumV_scale,sumV_scale]
   grind
 rw[he,sum_comm] at hPt2
 have hEq:(fun i=>sumV (fun j=>a*a*(p j*indicator (K:=K) (U i) (marks j))))=(fun i=>a*a*hitMass p marks (U i)):=by
   funext i;rw[sumV_scale];rfl
 rw[hEq] at hPt2
 have hLower:=R141Packing.sum_le (fun _:Fin n=>a*a*b) (fun i=>a*a*hitMass p marks (U i))
   (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hMass i) (sq_nonneg a))
 rw[sum_const] at hLower
 have h:=Std.le_trans hLower hPt2
 grind
theorem actual_hull_variance_from_disjoint_gain (sup:SupExists (K:=K)){d m n:Nat}
 (P:Volume (V (K:=K) d) K)(A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hA:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (p:Fin m→K)(marks:Fin m→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (L:K)(hL:0≤L)(U:Fin n→V (K:=K) d→Prop)(hDis:∀i j,i≠j→∀x,U i x→¬U j x)
 (a b:K)(ha:0≤a)(hMass:∀i,b≤hitMass p marks (U i))
 (hGain:∀i j,U i (marks j)→a≤markedSingle sup p (fun z i=>stateInsert z (marks i)) (fun _=>False) L
   (fun z=>actualHullFunctional P A (stateInsert z (marks j))-actualHullFunctional P A z)):
 let G:=actualHullFunctional P A
 let ins:=fun z i=>stateInsert z (marks i)
 L*(n:K)*a*a*b≤markedSingle sup p ins (fun _=>False) L (fun z=>G z*G z)-
   markedSingle sup p ins (fun _=>False) L G*markedSingle sup p ins (fun _=>False) L G:=by
 dsimp
 let G:=actualHullFunctional P A
 let ins:=fun z i=>stateInsert z (marks i)
 let g:=fun j=>markedSingle sup p ins (fun _=>False) L (addOne ins G j)
 have hV:=finite_mark_disjoint_mean_square p hp0 marks U hDis g a b ha hGain hMass
 have hG:=hull_functional_bounded P A hAv hA hHull
 obtain ⟨B,hB,hGb⟩:=hG
 have hIns:∀s i j,ins (ins s i) j=ins (ins s j) i:=by
   intro s i j;funext x;apply propext;unfold ins stateInsert;grind
 have h1:=finite_marked_poisson_variance_lower sup p ins (fun _=>False) hp hp0 hIns L B hL hB G hGb
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hV hL
 change L*((n:K)*a*a*b)≤L*firstChaos sup p ins (fun _=>False) L G at h2
 have h3:=Std.le_trans h2 h1
 grind
end R141ReachableMarkBounds
#print axioms R141ReachableMarkBounds.actual_hull_variance_from_disjoint_gain

namespace R141ReachableMarkBounds
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141PoissonMarked R141HullContinuity R141FiniteHullSeparation R141HullLocalization R141CapVarianceCells R141AffineVarianceCells R141RobustHullCells R141AffineFrame R141WetUpper R141MarkedEmptiness R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_marked_cap_variance_lower (sup:SupExists (K:=K)){d m n:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(Lvol:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→P.valid (indicator B)∧vol P B=M.vol B)
 (A:V (K:=K) d→Prop)(hAv:P.valid (indicator A))(hA:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (F:Fin n→Frame (K:=K) d)(g u:Fin n→V (K:=K) d)(hu:∀i,∃j,u i j≠0)
 (p:Fin m→K)(marks:Fin m→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)(hMark:∀i,A (marks i))
 (r e:K)(hr:0<r)(he:0<e)(her:e≤r)(hSmall:2*(d:K)*e<r)
 (lam c C b v:K)(hLam:0≤lam)(hc:0<c)(hC:0≤C)(hv:0≤v)
 (hForbidden:∀i,hitMass p marks (forbiddenLow A (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i))))*lam≤C)
 (hRequired:∀i j,c≤hitMass p marks (oldAxisCells (F i) (g i) r e j)*lam)
 (hFactor:∀i,v≤Lvol.factor (F i)*power (e/2) d)
 (U:Fin n→V (K:=K) d→Prop)
 (hU:∀i,U i=Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e))
 (hDis:∀i j,i≠j→∀x,U i x→¬U j x)
 (hMass:∀i,b≤hitMass p marks (U i)):
 let G:=actualHullFunctional P A
 let ins:=fun z i=>stateInsert z (marks i)
 let q:=(SeriesValue sup C (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let a:=v*q
 lam*(n:K)*a*a*b≤markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-
   markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G:=by
 dsimp
 let q:=(SeriesValue sup C (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 have hZ:=partition_ge_one sup C hC
 have hcp:0<c/(1+c):=by have h:=OrderedRing.mul_pos hc (Field.IsOrdered.inv_pos_iff.mpr (show 0<1+c by grind));grind
 have hq:0≤q:=OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (Std.le_of_lt (R141PoissonAnalytic.power_positive _ hcp _))
 have ha:0≤v*q:=OrderedRing.mul_nonneg hv hq
 have hGain:∀i j,U i (marks j)→v*q≤markedSingle sup p (fun z i=>stateInsert z (marks i)) (fun _=>False) lam
   (fun z=>actualHullFunctional P A (stateInsert z (marks j))-actualHullFunctional P A z):=by
   intro i j hUij
   have hx:=hU i
   rw[hx] at hUij
   have h:=finite_marked_cap_gain_mean sup hd M Lvol P hAgree A (F i) (g i) (u i) (marks j) (hu i) p marks hp hp0 hMark (hMark j)
      r e hr he her hSmall hUij hHull (actualHullFunctional P A) (hull_functional_bounded P A hAv hA hHull) (actualHullFunctional_eq P A)
      lam c C hLam hc hC (hForbidden i) (hRequired i)
   exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right (hFactor i) hq) h
 exact actual_hull_variance_from_disjoint_gain sup P A hAv hA hHull p marks hp hp0 lam hLam U hDis (v*q) b ha hMass hGain
end R141ReachableMarkBounds
#print axioms R141ReachableMarkBounds.finite_marked_cap_variance_lower

