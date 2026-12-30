
import R141AffineVarianceCells
import R141PolarMultiplicityCentroidCaps
namespace R141CapVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141CapNet R141AffineVarianceCells R141CentroidOutline R141PolarGeometry
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem cap_centroid_variance_cells (sup:SupExists (K:=K)){A:Type}{d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(normal:A→V (K:=K) d)(off:A→K)
 (hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (u:V (K:=K) d)(a t:K)(ht:0<t)(hV:t≤M.vol (Capped (Body normal off) u a))
 (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a)))
 (δ:K)(hδ:0<δ)(hInner:ContainsBox δ (capShape normal off u a (centroid D))):
 let g:=centroid D
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let hfactor:=power (2*k⁻¹) d*power (2*coeffBound d) d
 ∃F:Frame (K:=K) d,
 Capped (Body normal off) u a g∧
 0<r∧0<e∧e≤r∧2*(d:K)*e<r∧
 (∀c,Cube (8*r) c→∀x,Located F g (Cell c e) x→HalfShape normal off g x∧Capped (Body normal off) u a x)∧
 (∀c,M.valid (Located F g (Cell c e))∧
    M.vol (Located F g (Cell c e))=L.factor F*power (2*e) d)∧
 t*hfactor⁻¹≤L.factor F:=by
 dsimp
 let C:=Body (capNorm normal u) (capOff off a)
 let g:=centroid D
 let S:=capShape normal off u a g
 let k:K:=power (2:K)⁻¹ d
 let h:=2*k⁻¹
 have hEq:C=Capped (Body normal off) u a:=body_cap_eq normal off u a
 have hC:M.valid C:=by rw[hEq];exact M.cap_valid _ hBody u a
 have hPos:0<M.vol C:=by rw[hEq];grind
 obtain ⟨hg,hSv,hSym,hConv,hLo,hHi,hSub⟩:=centroid_symmetric_core M (capNorm normal u) (capOff off a) hC D hPos
 have hG:C g:=hg
 have hGC:Capped (Body normal off) u a g:=by rw[←hEq];exact hg
 have hBC:Box R C:=by intro x hx i;rw[hEq] at hx;exact hBox x hx.1 i
 have hMax:MaxLinear S:=shape_max_linear sup (capNorm normal u) (capOff off a) g R hR hBC hg
 have hk:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hh:0<h:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hk)
 have hHp:=R141PoissonAnalytic.power_positive h hh d
 have hTC:t*(power h d)⁻¹≤M.vol S:=by
   have hT:t≤M.vol C:=by rw[hEq];exact hV
   have hHi':M.vol C≤power h d*M.vol S:=hHi
   have h2:=Std.le_trans hT hHi'
   apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hHp).1
   have e:(t*(power h d)⁻¹)*power h d=t:=by
     have hi:=Field.mul_inv_cancel (show power h d≠0 by grind)
     calc
       _=t*(power h d*(power h d)⁻¹):=by grind
       _=_:=by rw[hi];grind
   rw[e]
   have he:M.vol S*power h d=power h d*M.vol S:=by grind
   rw[he]
   exact h2
 obtain ⟨F,hr,he,her,hSmall,hIn,hMass,hF⟩:=variance_cells_from_symmetric_frame sup hd M L S hSv hConv hSym δ hδ hInner hMax g u (t*(power h d)⁻¹) (OrderedRing.mul_pos ht (Field.IsOrdered.inv_pos_iff.mpr hHp)) hTC
 refine ⟨F,hGC,hr,he,her,hSmall,?_,hMass,?_⟩
 · intro c hC x hx
   obtain ⟨v,⟨y,hy,hev⟩,hex⟩:=hIn c hC x hx
   have hY:Shape normal off g y:=by intro i;exact hy (.inl i)
   have hEf:(1/2:K)=(2:K)⁻¹:=by grind
   constructor
   · exact ⟨v,⟨y,hY,by rw[←hEf];exact hev⟩,hex⟩
   · have hyPlus:C (add g y):=((shape_actual_symmetry (capNorm normal u) (capOff off a) g y).mp hy).1
     have heq:x=mix (1/2) (add g y) g:=by
       rw[hex,hev];funext i;unfold mix add scale;grind
     rw[←hEq,heq]
     exact body_convex (capNorm normal u) (capOff off a) _ _ _ (by grind) (by grind) hyPlus hg
 · have hP2:=R141PoissonAnalytic.power_positive (2*coeffBound (K:=K) d) (OrderedRing.mul_pos (by grind) (coeff_positive d)) d
   have hA:power h d≠0:=by grind
   have hB:power (2*coeffBound (K:=K) d) d≠0:=by grind
   have hC:power h d*power (2*coeffBound (K:=K) d) d≠0:=by have h:=OrderedRing.mul_pos hHp hP2;grind
   have hInv:(power h d*power (2*coeffBound (K:=K) d) d)⁻¹=(power h d)⁻¹*(power (2*coeffBound (K:=K) d) d)⁻¹:=by
     have h1:=Field.mul_inv_cancel hA
     have h2:=Field.mul_inv_cancel hB
     have h3:=Field.mul_inv_cancel hC
     grind
   change t*(power h d*power (2*coeffBound (K:=K) d) d)⁻¹≤L.factor F
   rw[hInv]
   grind
end R141CapVarianceCells
#print axioms R141CapVarianceCells.cap_centroid_variance_cells

namespace R141CapVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141CapNet R141AffineVarianceCells
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def oldAxisCells {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(r e:K):Fin (d+d)→V (K:=K) d→Prop:=
 Fin.addCases (fun i=>Located F g (Cell (scale r (unitV i)) e)) (fun i=>Located F g (Cell (scale (-r) (unitV i)) e))
theorem old_axis_cells_disjoint {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(r e:K)(hr:0<r)(h:2*e<r):
 ∀i j,i≠j→∀x,oldAxisCells F g r e i x→¬oldAxisCells F g r e j x:=by
 intro i
 refine Fin.addCases ?_ ?_ i
 · intro i j;refine Fin.addCases ?_ ?_ j
   · intro j hne x hx hY
     have hij:i≠j:=by intro h;subst j;exact hne rfl
     unfold oldAxisCells at hx hY;rw[Fin.addCases_left] at hx hY
     exact ((axis_cells_pairwise r e hr h i j).1 hij).1 _ ((located_iff F g _ _).mp hx) ((located_iff F g _ _).mp hY)
   · intro j _ x hx hY
     unfold oldAxisCells at hx hY;rw[Fin.addCases_left] at hx;rw[Fin.addCases_right] at hY
     exact (axis_cells_pairwise r e hr h i j).2 _ ((located_iff F g _ _).mp hx) ((located_iff F g _ _).mp hY)
 · intro i j;refine Fin.addCases ?_ ?_ j
   · intro j _ x hx hY
     unfold oldAxisCells at hx hY;rw[Fin.addCases_right] at hx;rw[Fin.addCases_left] at hY
     exact (axis_cells_pairwise r e hr h j i).2 _ ((located_iff F g _ _).mp hY) ((located_iff F g _ _).mp hx)
   · intro j hne x hx hY
     have hij:i≠j:=by intro h;subst j;exact hne rfl
     unfold oldAxisCells at hx hY;rw[Fin.addCases_right] at hx hY
     exact ((axis_cells_pairwise r e hr h i j).1 hij).2 _ ((located_iff F g _ _).mp hx) ((located_iff F g _ _).mp hY)
def forbiddenLow {d:Nat}(A:V (K:=K) d→Prop)(u:V (K:=K) d)(l:K):V (K:=K) d→Prop:=fun x=>A x∧dot u x<l
theorem all_old_cell_above {d:Nat}(F:Frame (K:=K) d)(g u:V (K:=K) d)(r e:K)(hr:0<r)(he:0≤e)(her:e≤r):
 ∀i x,oldAxisCells F g r e i x→dot u g-(2*r)*lOne (localNormal F u)≤dot u x:=by
 let v:=localNormal F u
 have hL:0≤lOne v:=by unfold lOne;exact R141CapSupport.nonneg_sum _ (fun i=>mag_nonneg _)
 intro i;refine Fin.addCases ?_ ?_ i
 · intro i x hx
   unfold oldAxisCells at hx;rw[Fin.addCases_left] at hx
   let y:=unlocate F g x
   have hLocal:Cell (scale r (unitV i)) e y:=(located_iff F g _ _).mp hx
   have hB:=cell_in_cube _ r e (by grind) he (axis_center_cube i r (by grind)).1 _ hLocal
   have hD:=dot_abs_box v y (r+e) (by grind) hB
   have hLoc:=located_dot F g u y
   change dot u (locate F g (unlocate F g x))=dot u g+dot v y at hLoc
   rw[unlocate_inverse] at hLoc
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show r+e≤2*r by grind) hL
   have h2:=hD.1
   change dot u g-(2*r)*lOne v≤dot u x
   grind
 · intro i x hx
   unfold oldAxisCells at hx;rw[Fin.addCases_right] at hx
   let y:=unlocate F g x
   have hLocal:Cell (scale (-r) (unitV i)) e y:=(located_iff F g _ _).mp hx
   have hB:=cell_in_cube _ r e (by grind) he (axis_center_cube i r (by grind)).2 _ hLocal
   have hD:=dot_abs_box v y (r+e) (by grind) hB
   have hLoc:=located_dot F g u y
   change dot u (locate F g (unlocate F g x))=dot u g+dot v y at hLoc
   rw[unlocate_inverse] at hLoc
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show r+e≤2*r by grind) hL
   have h2:=hD.1
   change dot u g-(2*r)*lOne v≤dot u x
   grind
end R141CapVarianceCells
#print axioms R141CapVarianceCells.old_axis_cells_disjoint
#print axioms R141CapVarianceCells.all_old_cell_above

namespace R141CapVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141CapNet R141AffineVarianceCells R141MarkedEmptiness R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem cap_occupancy_volume_gain (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→P.valid (indicator B)∧vol P B=M.vol B)
 (A:V (K:=K) d→Prop)(F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)
 (xs:Fin m→V (K:=K) d)(hA:∀i,A (xs i))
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
 exact actual_affine_low_cell_gain sup hd M L P hAgree F g u x hu xs r e hr he her hSmall hPos hNeg hOld hx hHull hNew
end R141CapVarianceCells
#print axioms R141CapVarianceCells.cap_occupancy_volume_gain

