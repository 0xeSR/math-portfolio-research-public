import R141ReachableMarkBounds
import R141UniformCapVarianceV2
import R141HullVarianceLimit
import R141ExactSignatureBudgets
import R141CapSignatureQuantization
namespace R141LocalVolumeVariance
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem actual_affine_low_cell_gain (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (A:V (K:=K) d→Prop)(hAgree:∀B,M.valid B→(∀z,B z→A z)→P.valid (indicator B)∧vol P B=M.vol B)
 (F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)(xs:Fin m→V (K:=K) d)
 (r e:K)(hr:0<r)(he:0<e)(he1:e≤r)(hSmall:2*(d:K)*e<r)
 (hPos:∀i,∃j,Located F g (Cell (scale r (unitV i)) e) (xs j))
 (hNeg:∀i,∃j,Located F g (Cell (scale (-r) (unitV i)) e) (xs j))
 (hOld:∀j,dot u g-(2*r)*lOne (localNormal F u)≤dot u (xs j))
 (hx:Located F g (Cell (lowCorner (localNormal F u) (8*r)) e) x)
 (hHull:P.valid (indicator (Hull (TupleSet xs))))
 (hNew:P.valid (indicator (Hull (insert (TupleSet xs) x))))
 (hSub:∀z,Hull (insert (TupleSet xs) x) z→A z):
 L.factor F*power (e/2) d≤vol P (Hull (insert (TupleSet xs) x))-vol P (Hull (TupleSet xs)):=by
 let ys:=fun i=>unlocate F g (xs i)
 let y:=unlocate F g x
 let v:=localNormal F u
 let Q:=TransSet (scale (3/4) y) (Cube (e/4))
 have hQ:M.valid Q:=M.trans_valid _ _ (L.cube_valid _ (by grind))
 have hQvol:M.vol Q=power (e/2) d:=by
   unfold Q;rw[M.trans _ _ (L.cube_valid _ (by grind)),L.cube_volume _ (by grind),show 2*(e/4)=e/2 by grind]
 have hP:∀i,∃j,Cell (scale r (unitV i)) e (ys j):=by
   intro i;obtain ⟨j,hj⟩:=hPos i;exact ⟨j,(located_iff F g _ _).mp hj⟩
 have hN:∀i,∃j,Cell (scale (-r) (unitV i)) e (ys j):=by
   intro i;obtain ⟨j,hj⟩:=hNeg i;exact ⟨j,(located_iff F g _ _).mp hj⟩
 have hO:∀j, -(2*r)*lOne v≤dot v (ys j):=by
   intro j
   have h:=located_dot F g u (ys j)
   change dot u (locate F g (unlocate F g (xs j)))=dot u g+dot v (ys j) at h
   rw[unlocate_inverse] at h
   have h1:=hOld j
   change dot u g-(2*r)*lOne v≤dot u (xs j) at h1
   grind
 have hX:Cell (lowCorner v (8*r)) e y:=(located_iff F g _ _).mp hx
 have hGain:=low_corner_gain_set sup hd ys v y (local_normal_nonzero F u hu) r e hr he he1 hSmall hP hN hO hX
 have hV:=located_volume M L F g Q hQ
 have hEntered:∀z,Located F g Q z→Hull (insert (TupleSet xs) x) z∧¬Hull (TupleSet xs) z:=by
   intro z hz
   have h:=hGain _ ((located_iff F g Q z).mp hz)
   constructor
   · have h1:=hull_located F g _ _ h.1
     change Hull (Located F g (insert (TupleSet ys) (unlocate F g x))) (locate F g (unlocate F g z)) at h1
     rw[located_insert,located_tuple,unlocate_inverse] at h1
     exact h1
   · intro hOld
     apply h.2
     have hEq:Located F g (TupleSet ys)=TupleSet xs:=located_tuple F g xs
     rw[←hEq] at hOld
     exact hull_unlocated F g _ _ hOld
 have hW:=hAgree _ hV.1 (fun z hz=>hSub z (hEntered z hz).1)
 have h:=added_volume_lower P (Hull (TupleSet xs)) (Hull (insert (TupleSet xs) x)) (Located F g Q) hHull hNew hW.1 (fun z hz=>hull_insert _ _ _ hz) hEntered
 rw[hW.2,hV.2,hQvol] at h
 exact h
theorem cap_occupancy_volume_gain (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (A:V (K:=K) d→Prop)(hAgree:∀B,M.valid B→(∀z,B z→A z)→P.valid (indicator B)∧vol P B=M.vol B)
 (hCvx:Convex A)(F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)
 (xs:Fin m→V (K:=K) d)(hA:∀i,A (xs i))(hxA:A x)
 (r e:K)(hr:0<r)(he:0<e)(her:e≤r)(hSmall:2*(d:K)*e<r)
 (hOcc:Occupancy (forbiddenLow A u (dot u g-(2*r)*lOne (localNormal F u))) (oldAxisCells F g r e) (TupleSet xs))
 (hx:Located F g (Cell (lowCorner (localNormal F u) (8*r)) e) x)
 (hHull:P.valid (indicator (Hull (TupleSet xs))))
 (hNew:P.valid (indicator (Hull (insert (TupleSet xs) x)))):
 L.factor F*power (e/2) d≤vol P (Hull (insert (TupleSet xs) x))-vol P (Hull (TupleSet xs)):=by
 have hPos:∀i,∃j,Located F g (Cell (scale r (unitV i)) e) (xs j):=by
   intro i
   apply Classical.byContradiction
   intro hn
   apply hOcc.2 (Fin.castAdd d i)
   intro y hy
   obtain ⟨j,rfl⟩:=hy
   unfold oldAxisCells
   rw[Fin.addCases_left]
   exact fun h=>hn ⟨j,h⟩
 have hNeg:∀i,∃j,Located F g (Cell (scale (-r) (unitV i)) e) (xs j):=by
   intro i
   apply Classical.byContradiction
   intro hn
   apply hOcc.2 (Fin.natAdd d i)
   intro y hy
   obtain ⟨j,rfl⟩:=hy
   unfold oldAxisCells
   rw[Fin.addCases_right]
   exact fun h=>hn ⟨j,h⟩
 have hOld:∀j,dot u g-(2*r)*lOne (localNormal F u)≤dot u (xs j):=by
   intro j
   apply Classical.byContradiction
   intro hn
   apply hOcc.1 (xs j) ⟨j,rfl⟩
   exact ⟨hA j,by grind⟩
 have hSub:∀z,Hull (insert (TupleSet xs) x) z→A z:=by
   intro z hz
   induction hz with
   |base h=>
     rcases h with h|rfl
     · obtain ⟨i,rfl⟩:=h;exact hA i
     · exact hxA
   |convex ht ht1 _ _ ihx ihy=>exact hCvx _ _ _ ht ht1 ihx ihy
 exact actual_affine_low_cell_gain sup hd M L P A hAgree F g u x hu xs r e hr he her hSmall hPos hNeg hOld hx hHull hNew hSub
theorem finite_marked_cap_gain_mean (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(Lvol:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (A:V (K:=K) d→Prop)(hAgree:∀B,M.valid B→(∀z,B z→A z)→P.valid (indicator B)∧vol P B=M.vol B)
 (hCvx:Convex A)(F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)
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
     have hVal:=cap_occupancy_volume_gain sup hd M Lvol P A hAgree hCvx F g u x hu xs hA' hxA r e hr he her hSmall hOcc' hx hH hN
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
theorem finite_marked_cap_variance_lower (sup:SupExists (K:=K)){d m n:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(Lvol:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (A:V (K:=K) d→Prop)(hAgree:∀B,M.valid B→(∀z,B z→A z)→P.valid (indicator B)∧vol P B=M.vol B)(hAv:P.valid (indicator A))(hA:Convex A)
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
   have h:=finite_marked_cap_gain_mean sup hd M Lvol P A hAgree hA (F i) (g i) (u i) (marks j) (hu i) p marks hp hp0 hMark (hMark j)
      r e hr he her hSmall hUij hHull (actualHullFunctional P A) (hull_functional_bounded P A hAv hA hHull) (actualHullFunctional_eq P A)
      lam c C hLam hc hC (hForbidden i) (hRequired i)
   exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right (hFactor i) hq) h
 exact actual_hull_variance_from_disjoint_gain sup P A hAv hA hHull p marks hp hp0 lam hLam U hDis (v*q) b ha hMass hGain
theorem refined_all_list_mass {X:Type}{d m:Nat}(P:Expectation X K)(x0:X)
 (embed:X→V (K:=K) d)(q:X→Fin m)(center:Fin m→X)(e:K)(hNear:∀x,CoordNear e (embed x) (embed (center (q x))))
 (E:List (V (K:=K) d→Prop))(hQ:∀i,P.valid (fiberInd q i))
 (hE:∀B,B∈E→P.valid (indicator (fun x=>B (embed x)))):
 ∃N:Nat,∃Q:X→Fin N,∃r:Fin N→X,
 (∀i,P.valid (fiberInd Q i))∧(∀x,CoordNear (e+e) (embed x) (embed (r (Q x))))∧
 (∀B,B∈E→∀x,B (embed (r (Q x)))↔B (embed x))∧
 (∀B,B∈E→hitMass (pushWeight P Q) (fun i=>embed (r i)) B=P.E (indicator (fun x=>B (embed x)))):=by
 let k:=E.length
 let S:Fin k→X→Prop:=fun i x=>E.get i (embed x)
 have hS:∀i,P.valid (indicator (S i)):=fun i=>hE (E.get i) (E.get_mem i)
 obtain ⟨r,hR,hNear',hOld,hSig⟩:=refined_mark_quantizer P x0 embed q center e hNear S hQ hS
 let Q:=refineQuant q k S
 have hSig':∀B,B∈E→∀x,B (embed (r (Q x)))↔B (embed x):=by
   intro B hB x
   obtain ⟨j,hj⟩:=List.mem_iff_get.mp hB
   have h:=hSig x j
   change E.get j (embed (r (Q x)))↔E.get j (embed x) at h
   rw[hj] at h
   exact h
 refine ⟨refinedSize m k,Q,r,hR,hNear',hSig',?_⟩
 intro B hB
 have hInv:∀x,indicator (K:=K) (fun x=>B (embed x)) (r (Q x))=indicator (fun x=>B (embed x)) x:=by
   intro x
   by_cases h:B (embed x)
   · rw[ind_eq_one (fun x=>B (embed x)) (r (Q x)) ((hSig' B hB x).mpr h),ind_eq_one (fun x=>B (embed x)) x h]
   · rw[ind_eq_zero (fun x=>B (embed x)) (r (Q x)) (fun h'=>h ((hSig' B hB x).mp h')),ind_eq_zero (fun x=>B (embed x)) x h]
 have h:=invariant_pushforward P Q r hR (indicator (fun x=>B (embed x))) hInv
 exact h.2.symm
def allEventList {X:Type}{n k:Nat}(E:Fin n→Fin k→X→Prop)(U B:Fin n→X→Prop)(extra:List (X→Prop)):List (X→Prop):=
 (List.ofFn (fun i=>List.ofFn (E i))).flatten ++ List.ofFn U ++ List.ofFn B ++ extra
theorem all_event_mem {X:Type}{n k:Nat}(E:Fin n→Fin k→X→Prop)(U B:Fin n→X→Prop)(extra:List (X→Prop)):
 (∀i j,E i j∈allEventList E U B extra)∧(∀i,U i∈allEventList E U B extra)∧
 (∀i,B i∈allEventList E U B extra)∧(∀S,S∈extra→S∈allEventList E U B extra):=by
 constructor
 · intro i j;unfold allEventList;rw[List.mem_append,List.mem_append,List.mem_append]
   left;left;left
   exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
 constructor
 · intro i;unfold allEventList;rw[List.mem_append,List.mem_append,List.mem_append]
   exact Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
 constructor
 · intro i;unfold allEventList;rw[List.mem_append,List.mem_append,List.mem_append]
   exact Or.inl (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
 · intro S h;unfold allEventList;rw[List.mem_append];exact Or.inr h
theorem all_event_cases {X:Type}{n k:Nat}(E:Fin n→Fin k→X→Prop)(U B:Fin n→X→Prop)(extra:List (X→Prop))(S:X→Prop)
 (h:S∈allEventList E U B extra):
 (∃i j,E i j=S)∨(∃i,U i=S)∨(∃i,B i=S)∨S∈extra:=by
 unfold allEventList at h
 rw[List.mem_append,List.mem_append,List.mem_append] at h
 rcases h with ((h|h)|h)|h
 · left
   obtain ⟨l,hl,hS⟩:=List.mem_flatten.mp h
   obtain ⟨i,hi⟩:=List.mem_ofFn.mp hl
   rw[←hi] at hS
   obtain ⟨j,hj⟩:=List.mem_ofFn.mp hS
   exact ⟨i,j,hj⟩
 · right;left;exact List.mem_ofFn.mp h
 · right;right;left;exact List.mem_ofFn.mp h
 · right;right;right;exact h
theorem quantized_uniform_variance_lower (sup:SupExists (K:=K)){X:Type}{d n m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (A:V (K:=K) d→Prop)(hAgree:∀B,M.valid B→(∀z,B z→A z)→P.valid (indicator B)∧vol P B=M.vol B)(hAv:P.valid (indicator A))(hA:Convex A)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B (embed x))))
 (hMarkVol:∀B,M.valid B→(∀x,B x→A x)→Pmark.E (indicator (fun x=>B (embed x)))=M.vol B)
 (x0:X)(q:X→Fin m)(center:Fin m→X)(δ:K)(hNear:∀x,CoordNear δ (embed x) (embed (center (q x))))(hQ:∀i,Pmark.valid (fiberInd q i))
 (F:Fin n→Frame (K:=K) d)(g u:Fin n→V (K:=K) d)(hu:∀i,∃j,u i j≠0)
 (r e f t lam:K)(hr:0<r)(he:0<e)(her:e≤r)(hSmall:2*(d:K)*e<r)(hf:0<f)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)
 (hFactor:∀i,f*t≤L.factor (F i))
 (hE:∀i j,M.valid (oldAxisCells (F i) (g i) r e j)∧f*t*power (2*e) d≤M.vol (oldAxisCells (F i) (g i) r e j)∧(∀x,oldAxisCells (F i) (g i) r e j x→A x))
 (hU:∀i,let U:=Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e)
  M.valid U∧f*t*power (2*e) d≤M.vol U∧(∀x,U x→A x))
 (hDis:∀i j,i≠j→∀x,Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e) x→
   ¬Located (F j) (g j) (Cell (lowCorner (localNormal (F j) (u j)) (8*r)) e) x)
 (hB:∀i,let B:=forbiddenLow A (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i)))
  M.valid B∧M.vol B≤t)
 (extra:List (V (K:=K) d→Prop))(hExtra:∀B,B∈extra→M.valid B):
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 ∃N:Nat,∃Q:X→Fin N,∃rep:Fin N→X,
 (∀i,Pmark.valid (fiberInd Q i))∧
 (∀x,CoordNear (δ+δ) (embed x) (embed (rep (Q x))))∧
 (∀B,B∈extra→∀x,B (embed (rep (Q x)))↔B (embed x))∧
 let p:=pushWeight Pmark Q
 let marks:=fun i=>embed (rep i)
 let G:=actualHullFunctional P A
 let ins:=fun z i=>stateInsert z (marks i)
 (n:K)*t*t*(v*qProb)*(v*qProb)*c≤
 markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-
   markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G:=by
 dsimp
 let E:=fun i=>oldAxisCells (F i) (g i) r e
 let U:=fun i=>Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e)
 let B:=fun i=>forbiddenLow A (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i)))
 let all:=allEventList E U B extra
 have hAll:∀S,S∈all→M.valid S:=by
   intro S hS
   rcases all_event_cases E U B extra S hS with ⟨i,j,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|h
   · exact (hE i j).1
   · exact (hU i).1
   · exact (hB i).1
   · exact hExtra S h
 obtain ⟨N,Q,rep,hR,hNear',hSig,hExact⟩:=refined_all_list_mass Pmark x0 embed q center δ hNear all hQ (fun S hS=>hMarkValid S (hAll S hS))
 have hMem:=all_event_mem E U B extra
 refine ⟨N,Q,rep,hR,hNear',fun S hS=>hSig S (hMem.2.2.2 S hS),?_⟩
 let p:=pushWeight Pmark Q
 let marks:=fun i=>embed (rep i)
 have hEq:∀S,S∈all→(∀x,S x→A x)→hitMass p marks S=M.vol S:=by
   intro S hS hSub
   exact (hExact S hS).trans (hMarkVol S (hAll S hS) hSub)
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 have hc:0<c:=OrderedRing.mul_pos hf (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) he) _)
 have hv:0<v:=OrderedRing.mul_pos hf (R141PoissonAnalytic.power_positive _ (by grind) _)
 have hFF:∀i,v*t≤L.factor (F i)*power (e/2) d:=by
   intro i
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (hFactor i) (Std.le_of_lt (R141PoissonAnalytic.power_positive (e/2) (by grind) d))
   unfold v
   grind
 have hFor:∀i,hitMass p marks (B i)*lam≤1:=by
   intro i
   rw[hEq _ (hMem.2.2.1 i) (fun _ h=>h.1)]
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (hB i).2 hLam
   grind
 have hReq:∀i j,c≤hitMass p marks (E i j)*lam:=by
   intro i j
   rw[hEq _ (hMem.1 i j) (hE i j).2.2]
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (hE i j).2.1 hLam
   have e1:f*t*power (2*e) d*lam=(lam*t)*c:=by unfold c;grind
   rw[e1,hLT] at h
   have e2:1*c=c:=by grind
   rw[e2] at h
   exact h
 have hLow:∀i,c*t≤hitMass p marks (U i):=by
   intro i
   rw[hEq _ (hMem.2.1 i) (hU i).2.2]
   have h:=(hU i).2.1
   unfold c
   grind
 have h:=finite_marked_cap_variance_lower sup hd M L P A hAgree hAv hA hHull F g u hu p marks
    (push_weights_sum Pmark Q hR) (push_weight_nonneg Pmark Q hR) (fun i=>hEmbed (rep i)) r e hr he her hSmall
    lam c 1 (c*t) (v*t) hLam hc (by grind) (OrderedRing.mul_nonneg (by grind) (by grind)) hFor hReq hFF U (fun _=>rfl) hDis hLow
 dsimp at h
 change (n:K)*t*t*(v*qProb)*(v*qProb)*c≤_
 have heq:lam*(n:K)*(v*t*qProb)*(v*t*qProb)*(c*t)=(n:K)*t*t*(v*qProb)*(v*qProb)*c:=by
   calc
     _=(lam*t)*((n:K)*t*t*(v*qProb)*(v*qProb)*c):=by grind
     _=_:=by rw[hLT];grind
 rw[heq] at h
 exact h
theorem quantized_selected_cap_variance_lower (sup:SupExists (K:=K)){X A:Type}{d n m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (hAgree:∀B,M.valid B→(∀z,B z→Body normal off z)→P.valid (indicator B)∧vol P B=M.vol B)
 (R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (hHull:∀S,Reach (Body normal off) S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,Body normal off (embed x))
 (hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B (embed x))))
 (hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B (embed x)))=M.vol B)
 (x0:X)(q:X→Fin m)(center:Fin m→X)(δ:K)(hNear:∀x,CoordNear δ (embed x) (embed (center (q x))))(hQ:∀i,Pmark.valid (fiberInd q i))
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(hu:∀i,∃j,u i j≠0)
 (t lam:K)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (η:Fin n→K)(hη:∀i,0<η i)(hInner:∀i,ContainsBox (η i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x))
 (extra:List (V (K:=K) d→Prop))(hExtra:∀B,B∈extra→M.valid B):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 ∃N:Nat,∃Q:X→Fin N,∃rep:Fin N→X,
 (∀i,Pmark.valid (fiberInd Q i))∧
 (∀x,CoordNear (δ+δ) (embed x) (embed (rep (Q x))))∧
 (∀B,B∈extra→∀x,B (embed (rep (Q x)))↔B (embed x))∧
 let p:=pushWeight Pmark Q
 let marks:=fun i=>embed (rep i)
 let G:=actualHullFunctional P (Body normal off)
 let ins:=fun z i=>stateInsert z (marks i)
 (n:K)*t*t*(v*qProb)*(v*qProb)*c≤
 markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-
   markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G:=by
 dsimp
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let f:K:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let g:=fun i=>centroid (D i)
 obtain ⟨F,hr,he,her,hSmall,hf,hFactor,hE,hU,hDis',hB⟩:=
   half_cell_net_variance sup hd M L normal off hAv R hR hBox u a t ht hCap D η hη hInner hDis
 exact quantized_uniform_variance_lower sup hd M L P (Body normal off) hAgree (hAgree _ hAv (fun _ h=>h)).1 (body_convex normal off)
    hHull Pmark embed hEmbed hMarkValid hMarkVol x0 q center δ hNear hQ F g u hu r e f t lam hr he her hSmall hf ht hLam hLT hFactor hE hU hDis' hB extra hExtra
theorem continuous_mark_uniform_variance_lower (sup:SupExists (K:=K)){A:Type}{d n:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (hAgree:∀B,M.valid B→(∀z,B z→Body normal off z)→P.valid (indicator B)∧vol P B=M.vol B)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))
 (hHull:∀S,Reach (Body normal off) S→P.valid (indicator (Hull S)))
 (Pmark:Expectation {x:V (K:=K) d // Body normal off x} K)
 (hMarkValid:∀B,M.valid B→Pmark.valid (indicator (fun x=>B x.val)))
 (hMarkVol:∀B,M.valid B→(∀x,B x→Body normal off x)→Pmark.E (indicator (fun x=>B x.val))=M.vol B)
 (x0:{x:V (K:=K) d // Body normal off x})
 (hBall:∀eps (c:{x:V (K:=K) d // Body normal off x}),Pmark.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (S:SliceVolumeModel d K (R+(d:K)) C)
 (hSlice:∀k (ys:Fin k→{x:V (K:=K) d // Body normal off x}),vol P (Hull (TupleSet (fun i=>(ys i).val)))=S.vol (Hull (TupleSet (fun i=>(ys i).val))))
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(hu:∀i,∃j,u i j≠0)
 (t lam:K)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (η:Fin n→K)(hη:∀i,0<η i)(hInner:∀i,ContainsBox (η i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x))
 (hAdm1:∀k,tupleAdmissible Pmark k (fun ys=>actualHullFunctional P (Body normal off) (TupleSet (fun i=>(ys i).val))))
 (hAdm2:∀k,tupleAdmissible Pmark k (fun ys=>let z:=actualHullFunctional P (Body normal off) (TupleSet (fun i=>(ys i).val));z*z)):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let G:=actualHullFunctional P (Body normal off)
 let mean:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>G (TupleSet (fun i=>(ys i).val))))
 let sec:=PoissonExpectation sup lam (fun k=>tupleAverage Pmark k (fun ys=>let z:=G (TupleSet (fun i=>(ys i).val));z*z))
 (n:K)*t*t*(v*qProb)*(v*qProb)*c≤sec-mean*mean:=by
 dsimp
 classical
 let A0:=Body normal off
 let X:Type:={x:V (K:=K) d // A0 x}
 let G:=actualHullFunctional P A0
 let embed:=fun x:X=>x.val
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
 let m:=fun j=>Classical.choose (hNets j)
 let centers:=fun j=>Classical.choose (Classical.choose_spec (hNets j))
 have hNet:∀j (x:X),∃i,CoordNear (δ j) x.val (centers j i).val:=fun j=>Classical.choose_spec (Classical.choose_spec (hNets j))
 let q0:=fun j=>firstQuantizer A0 (δ j) (centers j) (hNet j)
 have hQ0:∀j i,Pmark.valid (fiberInd (q0 j) i):=fun j=>first_quantizer_valid A0 (δ j) (centers j) (hNet j) Pmark (fun i=>hBall (δ j) (centers j i))
 have hNear0:∀j (x:X),CoordNear (δ j) x.val (centers j (q0 j x)).val:=fun j x=>(first_quantizer_spec A0 (δ j) (centers j) (hNet j) x).1
 let hQuant:=fun j=>quantized_selected_cap_variance_lower sup hd M L P normal off hAv hAgree R hR hBox hHull Pmark embed (fun x=>x.property)
    hMarkValid hMarkVol x0 (q0 j) (centers j) (δ j) (hNear0 j) (hQ0 j) u a hu t lam ht hLam hLT hCap D η hη hInner hDis [] (fun _ h=>False.elim (List.not_mem_nil h))
 let N:=fun j=>Classical.choose (hQuant j)
 let Q:=fun j=>Classical.choose (Classical.choose_spec (hQuant j))
 let rep:=fun j=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 have hSpec:=fun j=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 have hQ:∀j i,Pmark.valid (fiberInd (Q j) i):=fun j=>(hSpec j).1
 have hNear:∀j x,CoordNear (eps j) (embed x) (embed (rep j (Q j x))) :=by
   intro j x
   have h:CoordNear (δ j+δ j) (embed x) (embed (rep j (Q j x))):=(hSpec j).2.1 x
   have he:δ j+δ j=eps j:=by unfold δ;grind
   rw[he] at h
   exact h
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let f:K:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 let lower:=(n:K)*t*t*(v*qProb)*(v*qProb)*c
 have hFinite:∀j,let p:=pushWeight Pmark (Q j)
    let ins:=fun z i=>stateInsert z (embed (rep j i))
    lower≤markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-
       markedSingle sup p ins (fun _=>False) lam G*markedSingle sup p ins (fun _=>False) lam G:=fun j=>(hSpec j).2.2.2
 exact quantized_hull_variance_limit sup P A0 (hAgree _ hAv (fun _ h=>h)).1 (body_convex normal off) hHull Pmark embed (fun x=>x.property)
   R C hC hBox S hSlice N Q rep hQ eps (fun j=>Std.le_of_lt (hEps j)) hEps1 (reciprocal_null sup) hNear lam hLam lower hAdm1 hAdm2 hFinite
end R141LocalVolumeVariance
#print axioms R141LocalVolumeVariance.actual_affine_low_cell_gain
#print axioms R141LocalVolumeVariance.cap_occupancy_volume_gain
#print axioms R141LocalVolumeVariance.finite_marked_cap_gain_mean
#print axioms R141LocalVolumeVariance.finite_marked_cap_variance_lower
#print axioms R141LocalVolumeVariance.quantized_selected_cap_variance_lower
#print axioms R141LocalVolumeVariance.continuous_mark_uniform_variance_lower

