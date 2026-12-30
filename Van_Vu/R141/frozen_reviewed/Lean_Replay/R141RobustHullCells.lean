
import R141FiniteHullSeparation
import R141DyadicEnvelopeBudgets
namespace R141RobustHullCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141DyadicEnvelopeBudgets
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Cell {d:Nat}(c:V (K:=K) d)(r:K)(x:V (K:=K) d):Prop:=∀i,Bound r (x i-c i)
noncomputable def lOne {d:Nat}(u:V (K:=K) d):K:=R141Polar.sumV (fun i=>mag (u i))
theorem dot_abs_box {d:Nat}(u x:V (K:=K) d)(r:K)(hr:0≤r)(h:∀i,Bound r (x i)):
 Bound (r*lOne u) (dot u x):=by
 unfold dot lOne
 have hW:∀i,Bound (r*mag (u i)) (u i*x i):=by
   intro i
   have hP:=bound_product _ _ _ _ (mag_nonneg (u i)) hr (mag_bound _) (h i)
   have e:mag (u i)*r=r*mag (u i):=by grind
   rw[e] at hP
   exact hP
 constructor
 · have hL:=R141Packing.sum_le (fun i=> -(r*mag (u i))) (fun i=>u i*x i) (fun i=>(hW i).1)
   have e:(fun i=> -(r*mag (u i)))=(fun i=>(-r)*mag (u i)):=by funext i;grind
   rw[e,R141Polar.sumV_scale] at hL
   grind
 · have hU:=R141Packing.sum_le (fun i=>u i*x i) (fun i=>r*mag (u i)) (fun i=>(hW i).2)
   rwa[R141Polar.sumV_scale] at hU
theorem cell_dot_bound {d:Nat}(u c x:V (K:=K) d)(r:K)(hr:0≤r)(h:Cell c r x):
 Bound (r*lOne u) (dot u x-dot u c):=by
 have hB:=dot_abs_box u (sub x c) r hr h
 rw[dot_sub] at hB
 exact hB
theorem robust_axis_cell_hull (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)(xs:Fin m→V (K:=K) d)
 (r e:K)(_hr:0<r)(he:0<e)(hSmall:2*(d:K)*e<r)
 (hPos:∀i,∃j,Cell (scale r (unitV i)) e (xs j))
 (hNeg:∀i,∃j,Cell (scale (-r) (unitV i)) e (xs j)):
 ∀x,(∀i,Bound e (x i))→Hull (TupleSet xs) x:=by
 intro x hx
 apply Classical.byContradiction
 intro hNo
 obtain ⟨f,hf⟩:=finite_hull_separator sup xs x hNo
 obtain ⟨u,hu⟩:=affine_linear_form f hf.1
 obtain ⟨i,hi⟩:=finite_maximum_index (fun i:Fin d=>mag (u i)) hd
 let M:=mag (u i)
 have hM0:0≤M:=mag_nonneg _
 have hL:lOne u≤(d:K)*M:=by
   unfold lOne
   have h:=R141Packing.sum_le (fun j=>mag (u j)) (fun _=>M) hi
   rw[sum_const] at h
   exact h
 have hxBound:=dot_abs_box u x e (by grind) hx
 have hL2:=OrderedRing.mul_le_mul_of_nonneg_left hL (show 0≤e by grind)
 have hX:dot u x≤e*((d:K)*M):=Std.le_trans hxBound.2 hL2
 have hHit:∃j,dot u (xs j)≥r*M-e*lOne u:=by
   by_cases h:0≤u i
   · obtain ⟨j,hj⟩:=hPos i
     have hB:=cell_dot_bound u _ _ e (by grind) hj
     rw[dot_scale,dot_unit] at hB
     have hm:M=u i:=by unfold M mag;rw[if_pos h]
     refine ⟨j,?_⟩
     have hb:=hB.1
     rw[hm]
     grind
   · obtain ⟨j,hj⟩:=hNeg i
     have hB:=cell_dot_bound u _ _ e (by grind) hj
     rw[dot_scale,dot_unit] at hB
     have hm:M= -u i:=by unfold M mag;rw[if_neg h]
     refine ⟨j,?_⟩
     have hb:=hB.1
     rw[hm]
     grind
 obtain ⟨j,hj⟩:=hHit
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hSmall) hM0
 have hC:dot u x≤dot u (xs j):=by grind
 have hNegF:=hf.2.1 (xs j) ⟨j,rfl⟩
 have hXf:=hf.2.2
 rw[hu] at hNegF hXf
 grind
end R141RobustHullCells
#print axioms R141RobustHullCells.dot_abs_box
#print axioms R141RobustHullCells.robust_axis_cell_hull

namespace R141RobustHullCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141SimplexEvent
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def lowCorner {d:Nat}(u:V (K:=K) d)(r:K):V (K:=K) d:=open Classical in fun i=>if 0≤u i then -r else r
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_low_corner {d:Nat}(u:V (K:=K) d)(r:K):dot u (lowCorner u r)= -r*lOne u:=by
 unfold dot lOne
 have h:(fun i=>u i*lowCorner u r i)=(fun i=>(-r)*mag (u i)):=by
   funext i
   unfold lowCorner mag
   by_cases h:0≤u i
   · rw[if_pos h,if_pos h];grind
   · rw[if_neg h,if_neg h];grind
 rw[h,sumV_scale]
theorem lOne_positive {d:Nat}(u:V (K:=K) d)(h:∃i,u i≠0):0<lOne u:=by
 obtain ⟨i,hi⟩:=h
 have hM:0<mag (u i):=by unfold mag;split <;> grind
 have hh:=R141CapSupport.sum_ge_term (fun i=>mag (u i)) (fun i=>mag_nonneg _) i
 unfold lOne
 grind
theorem hull_dot_lower {d:Nat}(S:V (K:=K) d→Prop)(u:V (K:=K) d)(l:K)(h:∀x,S x→l≤dot u x):
 ∀x,Hull S x→l≤dot u x:=by
 intro x hx
 induction hx with
 |base hx=>exact h _ hx
 |@convex x y t ht ht1 hx hy ihx ihy=>
   rw[dot_mix]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left ihx ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left ihy (show 0≤1-t by grind)
   grind
theorem low_corner_gain_set (sup:SupExists (K:=K)){d m:Nat}(hd:0<d)(xs:Fin m→V (K:=K) d)
 (u x:V (K:=K) d)(hu:∃i,u i≠0)(r e:K)(hr:0<r)(he:0<e)(he1:e≤r)(hSmall:2*(d:K)*e<r)
 (hPos:∀i,∃j,Cell (scale r (unitV i)) e (xs j))
 (hNeg:∀i,∃j,Cell (scale (-r) (unitV i)) e (xs j))
 (hOld:∀j, -(2*r)*lOne u≤dot u (xs j))
 (hx:Cell (lowCorner u (8*r)) e x):
 ∀z,TransSet (scale (3/4) x) (Cube (e/4)) z→Hull (insert (TupleSet xs) x) z∧¬Hull (TupleSet xs) z:=by
 intro z hz
 obtain ⟨w,hw,hz⟩:=hz
 let y:=scale 4 w
 have hy:Cube e y:=by
   intro i
   have hW:=hw i
   unfold Cube at hW
   unfold y scale Bound at *
   constructor
   · have h:=OrderedRing.mul_le_mul_of_nonneg_left hW.1 (show 0≤(4:K) by grind);grind
   · have h:=OrderedRing.mul_le_mul_of_nonneg_left hW.2 (show 0≤(4:K) by grind);grind
 have hCube:=robust_axis_cell_hull sup hd xs r e hr he hSmall hPos hNeg y hy
 have hMix:z=mix (1/4) y x:=by
   rw[hz];funext i;unfold add scale mix y
   change (3/4:K)*x i+w i=(1/4:K)*(4*w i)+(1-(1/4:K))*x i
   have e1:(1/4:K)*4=1:=by grind
   have e2:(3/4:K)=1-(1/4:K):=by grind
   grind
 have hL:=lOne_positive u hu
 have hxB:=cell_dot_bound u _ _ e (by grind) hx
 rw[dot_low_corner] at hxB
 have hxU:dot u x≤ -(7*r)*lOne u:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right he1 (Std.le_of_lt hL)
   have h2:=hxB.2
   grind
 have hyB:=dot_abs_box u y e (by grind) hy
 have hyU:dot u y≤r*lOne u:=Std.le_trans hyB.2 (OrderedRing.mul_le_mul_of_nonneg_right he1 (Std.le_of_lt hL))
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hyU (show 0≤(1/4:K) by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hxU (show 0≤1-(1/4:K) by grind)
 have hR:=OrderedRing.mul_pos hr hL
 constructor
 · rw[hMix]
   exact Hull.convex (by grind) (by grind) (hull_insert _ _ _ hCube) (Hull.base (Or.inr rfl))
 · intro hHull
   have h:=hull_dot_lower (TupleSet xs) u (-(2*r)*lOne u) (fun y hy=>by obtain ⟨j,rfl⟩:=hy;exact hOld j) z hHull
   rw[hMix,dot_mix] at h
   grind
end R141RobustHullCells
#print axioms R141RobustHullCells.low_corner_gain_set

namespace R141RobustHullCells
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cell_translate {d:Nat}(c:V (K:=K) d)(e:K):Cell c e=TransSet c (Cube e):=by
 funext x;apply propext;constructor
 · intro hx;refine ⟨sub x c,hx,?_⟩
   funext i;unfold add sub;grind
 · intro hx;obtain ⟨y,hy,hx⟩:=hx
   intro i;rw[hx];have e:add c y i-c i=y i:=by unfold add;grind
   rw[e];exact hy i
theorem cell_in_cube {d:Nat}(c:V (K:=K) d)(r e:K)(_hr:0≤r)(_he:0≤e)(hC:Cube r c):
 ∀x,Cell c e x→Cube (r+e) x:=by
 intro x hx i
 have h1:=hC i
 have h2:=hx i
 unfold Bound at *
 grind
theorem axis_center_cube {d:Nat}(i:Fin d)(r:K)(hr:0≤r):
 Cube r (scale r (unitV i))∧Cube r (scale (-r) (unitV i)):=by
 constructor <;> intro j <;> unfold scale unitV <;> split <;> unfold Bound <;> grind
theorem corner_cube {d:Nat}(u:V (K:=K) d)(r:K)(hr:0≤r):Cube r (lowCorner u r):=by
 intro i;unfold lowCorner;split <;> unfold Bound <;> grind
theorem cells_separated {d:Nat}(c b:V (K:=K) d)(e:K)(i:Fin d)(h:2*e<c i-b i):
 ∀x,Cell c e x→¬Cell b e x:=by
 intro x hc hb
 have h2:=hc i
 have h3:=hb i
 unfold Bound at *
 grind
theorem axis_cells_pairwise {d:Nat}(r e:K)(hr:0<r)(h:2*e<r)(i j:Fin d):
 (i≠j→(∀x,Cell (scale r (unitV i)) e x→¬Cell (scale r (unitV j)) e x)∧
          (∀x,Cell (scale (-r) (unitV i)) e x→¬Cell (scale (-r) (unitV j)) e x))∧
 (∀x,Cell (scale r (unitV i)) e x→¬Cell (scale (-r) (unitV j)) e x):=by
 constructor
 · intro hij
   constructor
   · apply cells_separated _ _ e i
     unfold scale unitV;rw[if_pos rfl,if_neg hij];grind
   · apply cells_separated _ _ e j
     unfold scale unitV;rw[if_neg (Ne.symm hij),if_pos rfl];grind
 · apply cells_separated _ _ e i
   unfold scale unitV
   rw[if_pos rfl]
   by_cases hij:i=j
   · rw[if_pos hij];grind
   · rw[if_neg hij];grind
theorem corner_axis_disjoint {d:Nat}(u:V (K:=K) d)(r e:K)(hr:0<r)(h:2*e<r)(i:Fin d):
 (∀x,Cell (lowCorner u (8*r)) e x→¬Cell (scale r (unitV i)) e x)∧
 (∀x,Cell (lowCorner u (8*r)) e x→¬Cell (scale (-r) (unitV i)) e x):=by
 by_cases hi:0≤u i
 · constructor <;> intro x hx hAxis
   · apply cells_separated (scale r (unitV i)) (lowCorner u (8*r)) e i _ x hAxis hx
     unfold scale unitV lowCorner;rw[if_pos rfl,if_pos hi];grind
   · apply cells_separated (scale (-r) (unitV i)) (lowCorner u (8*r)) e i _ x hAxis hx
     unfold scale unitV lowCorner;rw[if_pos rfl,if_pos hi];grind
 · constructor <;> apply cells_separated _ _ e i <;>
   unfold scale unitV lowCorner <;> rw[if_pos rfl,if_neg hi] <;> grind
end R141RobustHullCells
#print axioms R141RobustHullCells.axis_cells_pairwise
#print axioms R141RobustHullCells.corner_axis_disjoint

