
import R141RobustHullCells
import R141CentroidSymmetricCore
namespace R141AffineVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def locate {d:Nat}(F:Frame (K:=K) d)(g x:V (K:=K) d):V (K:=K) d:=add g (F.synth x)
def unlocate {d:Nat}(F:Frame (K:=K) d)(g x:V (K:=K) d):V (K:=K) d:=F.coord (sub x g)
def Located {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(S:V (K:=K) d→Prop):V (K:=K) d→Prop:=TransSet g (Image F.synth S)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem locate_inverse {d:Nat}(F:Frame (K:=K) d)(g x:V (K:=K) d):unlocate F g (locate F g x)=x:=by
 unfold unlocate locate
 have h:sub (add g (F.synth x)) g=F.synth x:=by funext i;unfold sub add;grind
 rw[h,F.inverse_left]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unlocate_inverse {d:Nat}(F:Frame (K:=K) d)(g x:V (K:=K) d):locate F g (unlocate F g x)=x:=by
 unfold unlocate locate;rw[F.inverse_right]
 funext i;unfold sub add;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_iff {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(S:V (K:=K) d→Prop)(x:V (K:=K) d):
 Located F g S x↔S (unlocate F g x):=by
 constructor
 · intro h;obtain ⟨y,⟨z,hz,h1⟩,he⟩:=h
   have e:x=locate F g z:=by unfold locate;rw[h1];exact he
   rw[e,locate_inverse];exact hz
 · intro h
   exact ⟨F.synth (unlocate F g x),⟨unlocate F g x,h,rfl⟩, (unlocate_inverse F g x).symm⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem locate_mix {d:Nat}(F:Frame (K:=K) d)(g x y:V (K:=K) d)(t:K):
 locate F g (mix t x y)=mix t (locate F g x) (locate F g y):=by
 have h:mix t x y=add (scale t x) (scale (1-t) y):=rfl
 unfold locate
 rw[h,F.synth_lin.1,F.synth_lin.2,F.synth_lin.2]
 funext i;unfold mix add scale;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unlocate_mix {d:Nat}(F:Frame (K:=K) d)(g x y:V (K:=K) d)(t:K):
 unlocate F g (mix t x y)=mix t (unlocate F g x) (unlocate F g y):=by
 have h:=locate_mix F g (unlocate F g x) (unlocate F g y) t
 rw[unlocate_inverse,unlocate_inverse] at h
 rw[←h,locate_inverse]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_located {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(S:V (K:=K) d→Prop)(x:V (K:=K) d):
 Hull S x→Hull (Located F g S) (locate F g x):=by
 intro h;induction h with
 |base hx=>exact Hull.base ((located_iff F g S _).mpr (by rw[locate_inverse];exact hx))
 |@convex x y t ht ht1 hx hy ihx ihy=>rw[locate_mix];exact Hull.convex ht ht1 ihx ihy
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_unlocated {d:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(S:V (K:=K) d→Prop)(x:V (K:=K) d):
 Hull (Located F g S) x→Hull S (unlocate F g x):=by
 intro h;induction h with
 |base hx=>exact Hull.base ((located_iff F g S _).mp hx)
 |@convex x y t ht ht1 hx hy ihx ihy=>rw[unlocate_mix];exact Hull.convex ht ht1 ihx ihy
def localNormal {d:Nat}(F:Frame (K:=K) d)(u:V (K:=K) d):V (K:=K) d:=fun i=>dot u (F.synth (unitV i))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_dot {d:Nat}(F:Frame (K:=K) d)(g u x:V (K:=K) d):
 dot u (locate F g x)=dot u g+dot (localNormal F u) x:=by
 unfold locate localNormal
 rw[dot_add]
 have h:LinearScalar (fun x=>dot u (F.synth x)):=⟨fun a b=>by change dot u (F.synth (add a b))=dot u (F.synth a)+dot u (F.synth b);rw[F.synth_lin.1,dot_add],fun a b=>by change dot u (F.synth (scale a b))=a*dot u (F.synth b);rw[F.synth_lin.2,dot_scale]⟩
 rw[linear_scalar_dot _ h x]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem local_normal_nonzero {d:Nat}(F:Frame (K:=K) d)(u:V (K:=K) d)(h:∃i,u i≠0):
 ∃i,localNormal F u i≠0:=by
 apply Classical.byContradiction
 intro hn
 obtain ⟨i,hi⟩:=h
 have hZ:localNormal F u=zeroV:=by
   funext j;by_cases h:localNormal F u j=0
   · exact h
   · exact False.elim (hn ⟨j,h⟩)
 have h1:=located_dot F zeroV u (F.coord (unitV i))
 have h2:locate F zeroV (F.coord (unitV i))=unitV i:=by
   unfold locate;rw[F.inverse_right];funext j;unfold add zeroV;grind
 rw[h2,dot_unit,hZ] at h1
 have hZero:∀v:V (K:=K) d,dot zeroV v=0:=by
   intro v;unfold dot zeroV
   have e:(fun j=>(0:K)*v j)=(fun _:Fin d=>0):=by funext j;grind
   rw[e,sum_zero]
 rw[dot_comm u zeroV,hZero,hZero] at h1
 exact hi (by grind)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_volume {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(F:Frame (K:=K) d)(g:V (K:=K) d)(S:V (K:=K) d→Prop)(hS:M.valid S):
 M.valid (Located F g S)∧M.vol (Located F g S)=L.factor F*M.vol S:=by
 have h:=L.image_valid F S hS
 exact ⟨M.trans_valid g _ h,by unfold Located;rw[M.trans _ _ h,L.image_volume _ _ hS]⟩
end R141AffineVarianceCells
#print axioms R141AffineVarianceCells.located_dot
#print axioms R141AffineVarianceCells.hull_unlocated
#print axioms R141AffineVarianceCells.located_volume

namespace R141AffineVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141SimplexEvent
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_tuple {d m:Nat}(F:Frame (K:=K) d)(g:V (K:=K) d)(xs:Fin m→V (K:=K) d):
 Located F g (TupleSet (fun i=>unlocate F g (xs i)))=TupleSet xs:=by
 funext x;apply propext;rw[located_iff];constructor
 · intro h;obtain ⟨i,he⟩:=h
   refine ⟨i,?_⟩;have h:=congrArg (locate F g) he
   rw[unlocate_inverse,unlocate_inverse] at h
   exact h
 · intro h;obtain ⟨i,rfl⟩:=h;exact ⟨i,rfl⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_insert {d:Nat}(F:Frame (K:=K) d)(g x:V (K:=K) d)(S:V (K:=K) d→Prop):
 Located F g (insert S (unlocate F g x))=insert (Located F g S) x:=by
 funext y;apply propext;rw[located_iff];unfold R141HullLocalization.insert;rw[located_iff];constructor
 · intro h;rcases h with h|he
   · exact Or.inl h
   · right;have hh:=congrArg (locate F g) he;rw[unlocate_inverse,unlocate_inverse] at hh;exact hh
 · intro h;rcases h with h|he
   · exact Or.inl h
   · exact Or.inr (congrArg (unlocate F g) he)
theorem actual_affine_low_cell_gain (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→P.valid (indicator B)∧vol P B=M.vol B)
 (F:Frame (K:=K) d)(g u x:V (K:=K) d)(hu:∃i,u i≠0)(xs:Fin m→V (K:=K) d)
 (r e:K)(hr:0<r)(he:0<e)(he1:e≤r)(hSmall:2*(d:K)*e<r)
 (hPos:∀i,∃j,Located F g (Cell (scale r (unitV i)) e) (xs j))
 (hNeg:∀i,∃j,Located F g (Cell (scale (-r) (unitV i)) e) (xs j))
 (hOld:∀j,dot u g-(2*r)*lOne (localNormal F u)≤dot u (xs j))
 (hx:Located F g (Cell (lowCorner (localNormal F u) (8*r)) e) x)
 (hHull:P.valid (indicator (Hull (TupleSet xs))))
 (hNew:P.valid (indicator (Hull (insert (TupleSet xs) x)))):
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
 have hW:=hAgree _ hV.1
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
 have h:=added_volume_lower P (Hull (TupleSet xs)) (Hull (insert (TupleSet xs) x)) (Located F g Q) hHull hNew hW.1 (fun z hz=>hull_insert _ _ _ hz) hEntered
 rw[hW.2,hV.2,hQvol] at h
 exact h
end R141AffineVarianceCells
#print axioms R141AffineVarianceCells.actual_affine_low_cell_gain

namespace R141AffineVarianceCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem located_cell_volume {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(F:Frame (K:=K) d)(g c:V (K:=K) d)(e:K)(he:0≤e):
 M.valid (Located F g (Cell c e))∧M.vol (Located F g (Cell c e))=L.factor F*power (2*e) d:=by
 rw[cell_translate]
 have h:=M.trans_valid c _ (L.cube_valid e he)
 have hV:=located_volume M L F g _ h
 rw[M.trans _ _ (L.cube_valid e he),L.cube_volume e he] at hV
 exact hV
theorem frame_half_cube {d:Nat}(S:V (K:=K) d→Prop)(F:Frame (K:=K) d)(g:V (K:=K) d)
 (hC:Convex S)(hS:Symmetric S)(h0:S zeroV)(hP:∀i,S (F.synth (unitV i))):
 ∀x,Located F g (Cube (power (2:K)⁻¹ d/2)) x→TransSet g (DilSet (1/2) S) x:=by
 intro x hx
 let y:=unlocate F g x
 have hy:Cube (power (2:K)⁻¹ d/2) y:=(located_iff F g _ _).mp hx
 have hY:Cube (power (2:K)⁻¹ d) (scale 2 y):=by
   intro i;have h:=hy i;unfold Cube Bound scale at *
   constructor
   · have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤(2:K) by grind);grind
   · have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤(2:K) by grind);grind
 have hInner:=frame_cube_inner S F hC hS h0 hP (F.synth (scale 2 y)) ⟨_,hY,rfl⟩
 refine ⟨F.synth y,⟨F.synth (scale 2 y),hInner,?_⟩,?_⟩
 · rw[F.synth_lin.2]
   funext i;change F.synth y i=(1/2:K)*(2*F.synth y i);grind
 · exact (unlocate_inverse F g x).symm
theorem variance_cells_from_symmetric_frame (_sup:SupExists (K:=K)){d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(S:V (K:=K) d→Prop)
 (hSvalid:M.valid S)(hC:Convex S)(hSym:Symmetric S)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ S)(hMax:MaxLinear S)
 (g u:V (K:=K) d)(t:K)(_ht:0<t)(hVol:t≤M.vol S):
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 ∃F:Frame (K:=K) d,
 0<r∧0<e∧e≤r∧2*(d:K)*e<r∧
 (∀c, Cube (8*r) c→∀x,Located F g (Cell c e) x→TransSet g (DilSet (1/2) S) x)∧
 (∀c,M.valid (Located F g (Cell c e))∧
    M.vol (Located F g (Cell c e))=L.factor F*power (2*e) d)∧
 t*(power (2*coeffBound d) d)⁻¹≤L.factor F:=by
 dsimp
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 have hk:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hr:0<r:=by unfold r;have h:=OrderedRing.mul_pos hk (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<32 by grind));grind
 have hdK:0<(d:K):=by cases d with |zero=>omega |succ d=>exact cast_succ_positive _
 have hD:0<4*((d:K)+1):=by grind
 have hE:0<e:=by unfold e;have h:=OrderedRing.mul_pos hr (Field.IsOrdered.inv_pos_iff.mpr hD);grind
 have hEeq:e*(4*((d:K)+1))=r:=by unfold e;have h:=Field.mul_inv_cancel (show 4*((d:K)+1)≠0 by grind);grind
 have h1:e≤r:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤4*((d:K)+1) by grind) (Std.le_of_lt hE)
   grind
 have h2:2*(d:K)*e<r:=by
   have h:=OrderedRing.mul_lt_mul_of_pos_right (show 2*(d:K)<4*((d:K)+1) by grind) hE
   grind
 have h3:8*r+e≤k/2:=by
   have he:32*r=k:=by unfold r;grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show (9:K)≤16 by grind) (Std.le_of_lt hr)
   grind
 have h0:S zeroV:=hBox _ (fun i=>by unfold zeroV Bound;grind)
 obtain ⟨F,hP,hB⟩:=frame_exists d S δ hδ hSym hBox hMax
 have hOuter:=M.mono _ _ hSvalid (L.image_valid F _ (L.cube_valid (coeffBound d) (coeff_nonnegative d))) (frame_cube_outer S F hB)
 rw[L.image_volume _ _ (L.cube_valid _ (coeff_nonnegative d)),L.cube_volume _ (coeff_nonnegative d)] at hOuter
 have hc:0<coeffBound (K:=K) d:=coeff_positive d
 have hPow:=R141PoissonAnalytic.power_positive (2*coeffBound (K:=K) d) (OrderedRing.mul_pos (by grind) hc) d
 have hFac:t*(power (2*coeffBound (K:=K) d) d)⁻¹≤L.factor F:=by
   have h:=Std.le_trans hVol hOuter
   apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hPow).1
   have hC:=Field.mul_inv_cancel (show power (2*coeffBound (K:=K) d) d≠0 by grind)
   have e:t*(power (2*coeffBound (K:=K) d) d)⁻¹*power (2*coeffBound (K:=K) d) d=t:=by grind
   rw[e]
   exact h
 refine ⟨F,hr,hE,h1,h2,?_,?_,hFac⟩
 · intro c hC x hx
   have hLocal:Cell c e (unlocate F g x):=(located_iff F g _ _).mp hx
   have hBox:=cell_in_cube c (8*r) e (by grind) (by grind) hC _ hLocal
   have hBox2:Cube (k/2) (unlocate F g x):=by
     intro i;have h:=hBox i;unfold Bound at *;grind
   exact frame_half_cube S F g ‹Convex S› hSym h0 hP x ((located_iff F g _ _).mpr hBox2)
 · intro c;exact located_cell_volume M L F g c e (by grind)
end R141AffineVarianceCells
#print axioms R141AffineVarianceCells.variance_cells_from_symmetric_frame

